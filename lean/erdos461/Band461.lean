import Tail461

open Finset

namespace Erdos461

def heavy (n t : ℕ) := (Icc (n+1) (n+t)).filter (fun m => t < smoothComponent t m)

def band (t k : ℕ) := Ioc (t / (k+1)) (t / k)

noncomputable def covered (n t k : ℕ) : Finset ℕ := by
  classical
  exact (band t k).filter (fun d => ∀ m ∈ Icc (n+1) (n+t), d ∣ m → m ∈ heavy n t)

private theorem comp_coprime {d t : ℕ} (hd : 0 < d) (hlt : d < t)
    (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    d.Coprime (l.filter (fun p => !(decide (p < t)))).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := ih (fun q hq => hl q (by simp [hq]))
    by_cases hpt : p < t
    · simpa [hpt] using h
    · have hp := hl p (by simp)
      have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd hd h
        omega)
      simpa [hpt] using hc.symm.mul_right h

theorem divisor_retained {m d t : ℕ} (hm : 0 < m) (hd : 0 < d) (hlt : d < t)
    (h : d ∣ m) : d ∣ smoothComponent t m := by
  have hc := comp_coprime hd hlt m.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  apply hc.dvd_mul_right.mp
  have he := (List.filter_append_perm (fun p : ℕ => decide (p < t)) m.primeFactorsList).prod_eq
  rw [List.prod_append, Nat.prod_primeFactorsList hm.ne'] at he
  rw [← he] at h
  exact h

private theorem factor_window {d t k x : ℕ} (hk : 0 < k) (hd : d ∈ band t k)
    (hdiv : d ∣ x) (hx : 0 < x) (ht : x ≤ t) :
    ∃ a : ℕ, x = a*d ∧ (a-1)*t < x*k ∧ x*k ≤ a*t := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hd
  have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp hl
  have h2 := (Nat.le_div_iff_mul_le hk).mp hu
  obtain ⟨a, ha⟩ := hdiv
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun he => by simp [he] at ha; omega)
  have hak : a ≤ k := by
    by_contra! h
    have : d * (k+1) ≤ d * a := Nat.mul_le_mul_left d h
    omega
  refine ⟨a, ha.trans (Nat.mul_comm _ _), ?_, ?_⟩
  · have h3 := Nat.mul_le_mul_left (a-1) h1.le
    have h4 : (a-1)*(k+1) < a*k := by
      have hh := Nat.sub_add_cancel ha0
      nlinarith
    have h5 := Nat.mul_lt_mul_of_pos_left h4 ((Nat.zero_le _).trans_lt hl)
    rw [ha]
    nlinarith
  · rw [ha, Nat.mul_comm d a, Nat.mul_assoc]
    exact Nat.mul_le_mul_left a h2

theorem unique_band_divisor {d e t k x : ℕ} (hk : 0 < k)
    (hd : d ∈ band t k) (he : e ∈ band t k) (h1 : d ∣ x) (h2 : e ∣ x)
    (hx : 0 < x) (ht : x ≤ t) : d = e := by
  obtain ⟨a, ha, hal, hau⟩ := factor_window hk hd h1 hx ht
  obtain ⟨b, hb, hbl, hbu⟩ := factor_window hk he h2 hx ht
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have := Nat.mul_le_mul_right t (show a ≤ b-1 by omega)
      omega
    · exact h
    · have := Nat.mul_le_mul_right t (show b ≤ a-1 by omega)
      omega
  subst b
  exact Nat.eq_of_mul_eq_mul_left (show 0 < a by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
    omega) (ha.symm.trans hb)

private theorem heavy_count (n t : ℕ) :
    (heavy n t).card +
      (((Icc (n+1) (n+t)).image (smoothComponent t)).filter (fun y => ¬ t < y)).card =
      f n t := by
  have inj : Set.InjOn (smoothComponent t) (heavy n t : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨hx', hhx⟩ := mem_filter.mp hx
    obtain ⟨hy', hhy⟩ := mem_filter.mp hy
    obtain ⟨hxl, hxu⟩ := mem_Icc.mp hx'
    obtain ⟨hyl, hyu⟩ := mem_Icc.mp hy'
    have hsf : 1 ≤ stepFactor t := by unfold stepFactor; split <;> decide
    rcases lt_trichotomy x y with h | h | h
    · have := label_spacing (by omega : 0 < x) h he
      have h' := Nat.mul_le_mul_right (smoothComponent t x) hsf
      omega
    · exact h
    · have := label_spacing (by omega : 0 < y) h he.symm
      have h' := Nat.mul_le_mul_right (smoothComponent t y) hsf
      omega
  have h := card_filter_add_card_filter_not
    (s := (Icc (n+1) (n+t)).image (smoothComponent t)) (fun y => t < y)
  unfold heavy at inj
  rw [filter_image, card_image_iff.mpr inj] at h
  exact h

theorem band_bound (n t k : ℕ) (hk : 2 ≤ k) :
    (t / k - t / (k+1)) + (heavy n t).card ≤ f n t + (covered n t k).card := by
  classical
  let uncovered := band t k \ covered n t k
  let labels := ((Icc (n+1) (n+t)).image (smoothComponent t)).filter (fun y => ¬ t < y)
  have hw : ∀ d ∈ uncovered, ∃ y ∈ labels, d ∣ y ∧ 0 < y := by
    intro d hd
    obtain ⟨hb, hc⟩ := mem_sdiff.mp hd
    have hn : ¬ ∀ m ∈ Icc (n+1) (n+t), d ∣ m → m ∈ heavy n t :=
      fun h => hc (mem_filter.mpr ⟨hb, h⟩)
    push Not at hn
    obtain ⟨m, hm, hd, hn⟩ := hn
    have hm0 : 0 < m := by have := (mem_Icc.mp hm).1; omega
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
    have hu' := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hu
    have := Nat.mul_le_mul_left d hk
    have hd0 := (Nat.zero_le _).trans_lt hl
    exact ⟨smoothComponent t m, mem_filter.mpr ⟨mem_image_of_mem _ hm,
      fun h => hn (mem_filter.mpr ⟨hm, h⟩)⟩,
      divisor_retained hm0 hd0 (by omega) hd, label_pos hm0 _⟩
  choose! g hg using hw
  have hu : uncovered.card ≤ labels.card := by
    apply card_le_card_of_injOn g (fun d hd => (hg d hd).1)
    intro d hd e he heq
    have he' : e ∣ g d := heq.symm ▸ (hg e he).2.1
    exact unique_band_divisor (by omega) (mem_sdiff.mp hd).1 (mem_sdiff.mp he).1
      (hg d hd).2.1 he' (hg d hd).2.2 (le_of_not_gt (mem_filter.mp (hg d hd).1).2)
  have hcov : covered n t k ⊆ band t k := filter_subset _ _
  have hb : uncovered.card + (covered n t k).card = (band t k).card :=
    card_sdiff_add_card_eq_card hcov
  rw [band, Nat.card_Ioc] at hb
  have hf : (heavy n t).card + labels.card = f n t := heavy_count _ _
  omega

theorem progression_in_heavy {n t k d : ℕ} (hk : 2 ≤ k) (hd : d ∈ covered n t k) :
    ∀ j : ℕ, j < k → (n / d + 1 + j) * d ∈ heavy n t := by
  intro j hj
  obtain ⟨hb, ha⟩ := mem_filter.mp hd
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
  have hd0 : 0 < d := (Nat.zero_le _).trans_lt hl
  have h1 := Nat.lt_mul_div_succ n hd0
  rw [Nat.mul_comm] at h1
  have h2 := Nat.div_mul_le_self n d
  have h3 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hu
  have h4 := Nat.mul_le_mul_right d (show 1+j ≤ k by omega)
  have h5 := Nat.mul_le_mul_right d (show 1 ≤ 1+j by omega)
  apply ha _ _ (dvd_mul_left _ _)
  apply mem_Icc.mpr
  rw [Nat.add_assoc, Nat.add_mul]
  rw [Nat.add_mul, one_mul] at h1
  rw [Nat.mul_comm d k] at h3
  omega

def bandDistances (n t : ℕ) :=
  band t 2 ∩ ((heavy n t ×ˢ heavy n t).image fun pair => pair.1 - pair.2)

theorem distance_bound (n t : ℕ) :
    t / 2 - t / 3 + (heavy n t).card ≤ f n t + (bandDistances n t).card := by
  have hs : covered n t 2 ⊆ bandDistances n t := by
    intro d hd
    have h := progression_in_heavy (le_refl 2) hd
    refine mem_inter.mpr ⟨(mem_filter.mp hd).1, mem_image.mpr
      ⟨(_, _), mem_product.mpr ⟨h 1 (by decide), h 0 (by decide)⟩, ?_⟩⟩
    simp only [Nat.add_zero, Nat.add_mul, Nat.one_mul]
    omega
  exact (band_bound n t 2 le_rfl).trans (Nat.add_le_add_left (card_le_card hs) _)

theorem linear_of_few_distances {n t C : ℕ} (hC : 1 ≤ C)
    (h : (bandDistances n t).card ≤ C * (heavy n t).card) :
    t ≤ (6 * C + 3) * f n t := by
  by_cases ht : t = 0
  · simp [ht]
  have hf : 0 < f n t := by
    apply card_pos.mpr
    exact ⟨_, mem_image_of_mem (smoothComponent t)
      (show n+1 ∈ Icc (n+1) (n+t) from mem_Icc.mpr (by omega))⟩
  have hl : (heavy n t).card ≤ f n t := by
    have := heavy_count n t
    omega
  have hmul := Nat.mul_le_mul_left (C-1) hl
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at hmul
  have h1 := Nat.mul_le_mul_right (heavy n t).card hC
  have h2 := Nat.mul_le_mul_right (f n t) hC
  have := distance_bound n t
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end Erdos461
