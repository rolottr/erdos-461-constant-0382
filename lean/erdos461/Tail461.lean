/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

-- Definitions from formal-conjectures 81b9ece3, ErdosProblems/461.lean.
namespace Erdos461

/-- The $t$-smooth component $s_t(n)$ of $n$: the product of all primes $p < t$ dividing $n$,
counted with multiplicity. -/
def smoothComponent (t n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (· < t)).prod

/-- The number $f(n,t)$ of distinct values of $s_t(m)$ for $m \in [n+1, n+t]$. -/
def f (n t : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + t)).image (smoothComponent t)).card

open Finset

noncomputable def high (n t : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (Icc (n + 1) (n + t)).filter fun m => ε * t < (smoothComponent t m : ℝ)

def stepFactor (t : ℕ) : ℕ := if 2 < t then 2 else 1

private theorem complementary_odd (l : List ℕ) (h : ∀ p ∈ l, Nat.Prime p)
    (t : ℕ) (ht : 2 < t) :
    (l.filter (fun p => !(decide (p < t)))).prod % 2 = 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hq := ih (fun q hq => h q (by simp [hq]))
    by_cases hpt : p < t
    · simpa [List.filter_cons, hpt] using hq
    · have hp := h p (by simp)
      have hp2 := hp.eq_two_or_odd.resolve_left (by omega)
      simp [hpt, Nat.mul_mod, hp2, hq]

theorem split_label {m : ℕ} (hm : 0 < m) (t : ℕ) :
    ∃ a : ℕ, m = smoothComponent t m * (stepFactor t * a + 1) := by
  let l := m.primeFactorsList
  let q := (l.filter (fun p => !(decide (p < t)))).prod
  have he : smoothComponent t m * q = m := by
    simpa [List.prod_append, smoothComponent, q, l, Nat.prod_primeFactorsList hm.ne'] using
      (List.filter_append_perm (fun p : ℕ => decide (p < t)) l).prod_eq
  suffices ∃ a, q = stepFactor t * a + 1 by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, he]⟩
  unfold stepFactor
  split
  · rename_i ht
    have hq : q % 2 = 1 := complementary_odd l
      (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) t ht
    exact ⟨q / 2, by omega⟩
  · have hq : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at he
      omega
    exact ⟨q - 1, by omega⟩

theorem label_pos {m : ℕ} (_hm : 0 < m) (t : ℕ) : 0 < smoothComponent t m :=
  Nat.pos_of_ne_zero (Nat.prod_mem_smoothNumbers m t).1

theorem label_spacing {x y t : ℕ} (hx : 0 < x) (hxy : x < y)
    (he : smoothComponent t x = smoothComponent t y) :
    x + stepFactor t * smoothComponent t x ≤ y := by
  obtain ⟨a, ha⟩ := split_label hx t
  obtain ⟨b, hb⟩ := split_label (hx.trans hxy) t
  rw [← he] at hb
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left (smoothComponent t x)
      (Nat.add_le_add_right (Nat.mul_le_mul_left (stepFactor t) h) 1)
    omega
  calc
    x + stepFactor t * smoothComponent t x =
        smoothComponent t x * (stepFactor t * (a + 1) + 1) := by
          calc
            _ = smoothComponent t x * (stepFactor t * a + 1) +
                stepFactor t * smoothComponent t x := congrArg (· + _) ha
            _ = _ := by ring
    _ ≤ smoothComponent t x * (stepFactor t * b + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _)
    _ = y := hb.symm

private theorem bin_unique {x y n b : ℕ} (hx : n + 1 ≤ x) (hy : n + 1 ≤ y)
    (hb : 0 < b) (he : (x - (n + 1)) / b = (y - (n + 1)) / b)
    (hxy : x + b ≤ y) : False := by
  have hu := Nat.lt_mul_div_succ (y - (n + 1)) hb
  rw [← he, Nat.mul_add, Nat.mul_one, Nat.mul_comm b] at hu
  have hl := Nat.div_mul_le_self (x - (n + 1)) b
  omega

theorem high_le {n t K : ℕ} {ε : ℝ}
    (hK : 1 ≤ (K : ℝ) * (stepFactor t : ℝ) * ε) :
    (high n t ε).card ≤ f n t * K := by
  classical
  let b := fun m => stepFactor t * smoothComponent t m
  have pos : ∀ m : ℕ, n + 1 ≤ m → 0 < b m := by
    intro m hm
    exact Nat.mul_pos (by unfold stepFactor; split <;> decide) (label_pos (by omega) _)
  unfold f
  rw [← card_range K, ← card_product]
  apply card_le_card_of_injOn (fun m => (smoothComponent t m, (m - (n+1)) / b m))
  · intro m hm
    obtain ⟨hi, hε⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    refine mem_product.mpr ⟨mem_image_of_mem _ hi, mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul (pos m hl)).mpr
    have h : t ≤ K * b m := by
      have hh : (t : ℝ) ≤ (K : ℝ) * (stepFactor t * (smoothComponent t m : ℝ)) := by
        calc
          _ = 1 * (t : ℝ) := (one_mul _).symm
          _ ≤ (K : ℝ) * stepFactor t * ε * t :=
            mul_le_mul_of_nonneg_right hK (by positivity)
          _ = (K : ℝ) * stepFactor t * (ε * t) := by ring
          _ ≤ (K : ℝ) * stepFactor t * smoothComponent t m :=
            mul_le_mul_of_nonneg_left hε.le (by positivity)
          _ = _ := by ring
      unfold b
      exact_mod_cast hh
    omega
  · intro x hx y hy he
    have hx' := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hy' := (mem_Icc.mp (mem_filter.mp hy).1).1
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have hb : b x = b y := congrArg (stepFactor t * ·) he₁
    rcases lt_trichotomy x y with h | h | h
    · rw [← hb] at he₂
      exact (bin_unique hx' hy' (pos x hx') he₂ (label_spacing (by omega) h he₁)).elim
    · exact h
    · rw [hb] at he₂
      exact (bin_unique hy' hx' (pos y hy') he₂.symm (label_spacing (by omega) h he₁.symm)).elim

theorem support_le (n t : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (f n t : ℝ) ≤ ε * t + (high n t ε).card := by
  classical
  let r := ⌊ε * t⌋₊
  have h : (Icc (n + 1) (n + t)).image (smoothComponent t) ⊆
      Icc 1 r ∪ (high n t ε).image (smoothComponent t) := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hd
    by_cases h : ε * t < (smoothComponent t m : ℝ)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hm, h⟩))
    · have hi := (mem_Icc.mp hm).1
      exact mem_union_left _ (mem_Icc.mpr ⟨label_pos (by omega) _, Nat.le_floor (le_of_not_gt h)⟩)
  have hc : f n t ≤ r + (high n t ε).card := by
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.add_le_add_left card_image_le _
  calc
    _ ≤ (r : ℝ) + (high n t ε).card := by exact_mod_cast hc
    _ ≤ _ := add_le_add_left (Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg _))) _

theorem linear_iff_tail :
    (∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)) ↔
    (∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ n t : ℕ, δ * (t : ℝ) ≤ ((high n t ε).card : ℝ)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c / 2, c / 2, by positivity, by positivity, fun n t => ?_⟩
    linarith [h n t, support_le n t (show 0 ≤ c / 2 by positivity)]
  · rintro ⟨ε, δ, hε, hδ, h⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hk : 0 < (K : ℝ) := lt_trans (by positivity) hK
    refine ⟨δ / K, by positivity, fun n t => ?_⟩
    have ha : 1 ≤ (K : ℝ) * (stepFactor t : ℝ) * ε := by
      have hs : (1 : ℝ) ≤ stepFactor t := by unfold stepFactor; split <;> norm_num
      refine ((div_lt_iff₀ hε).mp hK).le.trans ?_
      gcongr
      exact le_mul_of_one_le_right hk.le hs
    rw [div_mul_eq_mul_div, div_le_iff₀ hk]
    refine (h n t).trans ?_
    exact_mod_cast high_le (n := n) ha

example : f 0 2 = 1 := by decide +kernel
example : smoothComponent 5 8 = 8 := by decide +kernel
example : smoothComponent 5 5 = 1 := by decide +kernel

end Erdos461
