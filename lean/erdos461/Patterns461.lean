import Radical461

open Finset UniqueFactorizationMonoid

namespace Erdos461

def columns (t : ℕ) := (range t).filter Nat.Prime

def pattern (t : ℕ) (a : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (columns t).filter fun p => p ∣ a p + i

def patterns (t : ℕ) (a : ℕ → ℕ) := (Icc 1 t).image (pattern t a)

private theorem pattern_eq {t n : ℕ} {a : ℕ → ℕ}
    (ha : ∀ p ∈ columns t, n ≡ a p [MOD p]) {i : ℕ} (hi : 0 < i) :
    pattern t a i = (smoothComponent t (n+i)).primeFactors := by
  have hm : 0 < n + i := by omega
  ext p
  rw [pattern, mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd⟩
    have hc := (ha p hp).add_right i
    have hpn := Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨hlt, hprime⟩ := mem_filter.mp hp
    refine ⟨hprime, List.dvd_prod ?_, (label_pos hm _).ne'⟩
    exact List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList_iff_dvd hm.ne' hprime).mpr hpn,
      decide_eq_true (mem_range.mp hlt)⟩
  · rintro ⟨hprime, hd, _⟩
    have hs : smoothComponent t (n+i) ∈ Nat.smoothNumbers t := Nat.prod_mem_smoothNumbers _ _
    have hp : p ∈ columns t := mem_filter.mpr
      ⟨mem_range.mpr (Nat.mem_smoothNumbers'.mp hs p hprime hd), hprime⟩
    obtain ⟨v, hv⟩ := split_label hm t
    have hpn : p ∣ n+i := hv.symm ▸ hd.trans (dvd_mul_right _ _)
    exact ⟨hp, Nat.modEq_zero_iff_dvd.mp (((ha p hp).add_right i).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hpn))⟩

theorem patterns_card {t n : ℕ} {a : ℕ → ℕ}
    (ha : ∀ p ∈ columns t, n ≡ a p [MOD p]) :
    (patterns t a).card = (radicals n t).card := by
  have eq : patterns t a = (radicals n t).image Nat.primeFactors := by
    ext S
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      obtain ⟨h1, h2⟩ := mem_Icc.mp hi
      have hm : n+i ∈ Icc (n+1) (n+t) := mem_Icc.mpr (by omega)
      exact mem_image.mpr ⟨radical (smoothComponent t (n+i)),
        mem_image_of_mem _ (mem_image_of_mem _ hm),
        (Nat.primeFactors_radical _).trans (pattern_eq ha h1).symm⟩
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
      refine mem_image.mpr ⟨m-n, mem_Icc.mpr (by omega), ?_⟩
      rw [pattern_eq ha (by omega : 0 < m-n), Nat.add_sub_of_le (by omega : n ≤ m),
        Nat.primeFactors_radical]
  rw [eq]
  apply card_image_of_injOn
  intro r hr s hs he
  obtain ⟨x, _, rfl⟩ := mem_image.mp hr
  obtain ⟨y, _, rfl⟩ := mem_image.mp hs
  rw [Nat.primeFactors_radical, Nat.primeFactors_radical] at he
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors, he]

theorem realize_patterns (t : ℕ) (a : ℕ → ℕ) :
    ∃ n : ℕ, ∀ p ∈ columns t, n ≡ a p [MOD p] := by
  have hp : ∀ p ∈ columns t, Nat.Prime p := fun p h => (mem_filter.mp h).2
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset a id (columns t)
    (fun p h => (hp p h).ne_zero)
    (fun p hp' q hq' hpq => (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hpq)
  exact ⟨n, hn⟩

theorem linear_iff_patterns :
    (∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (a : ℕ → ℕ),
      c * (t : ℝ) ≤ ((patterns t a).card : ℝ)) := by
  rw [linear_iff_radicals]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun t a => ?_⟩
    obtain ⟨n, hn⟩ := realize_patterns t a
    rw [patterns_card hn]
    exact h n t
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n t => ?_⟩
    have ha : ∀ p ∈ columns t, n ≡ (fun _ => n) p [MOD p] := fun _ _ => Nat.ModEq.refl _
    rw [← patterns_card ha]
    exact h t _

example : (patterns 5 (fun _ => 0)).card = 3 := by decide +kernel

end Erdos461
