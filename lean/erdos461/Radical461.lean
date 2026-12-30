import Tail461

open Finset UniqueFactorizationMonoid

namespace Erdos461

noncomputable def radicals (n t : ℕ) : Finset ℕ :=
  ((Icc (n + 1) (n + t)).image (smoothComponent t)).image radical

private theorem next_multiple {m n t r K : ℕ} (hm : m ∈ Icc (n + 1) (n + t))
    (hr : 0 < r) (hd : r ∣ m) (hk : t ≤ K * r) :
    ∃ k ∈ Icc 1 K, (n / r + k) * r = m := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_comm r q] at *
  have hlo := (Nat.div_lt_iff_lt_mul hr).mpr (show n < q * r by omega)
  have hhi : q < n / r + K + 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := r)
    have h := Nat.lt_mul_div_succ n hr
    rw [Nat.mul_comm, Nat.add_mul, one_mul] at h
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  exact ⟨q - n / r, mem_Icc.mpr (by omega), by rw [Nat.add_sub_of_le hlo.le]⟩

private theorem square_cover {x D t : ℕ} (hx : 0 < x) (hD : 0 < D)
    (hr : D^2 * radical x ≤ t) (hlarge : D^2 * radical x < x) :
    ∃ d ∈ Ioc D (t / D), d^2 ∣ x := by
  let s := (Icc 1 D).filter (fun b => b^2 ∣ x)
  have hs : s.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hD⟩, by simp⟩⟩
  let b := s.max' hs
  obtain ⟨hb, hbdiv⟩ := mem_filter.mp (max'_mem s hs)
  obtain ⟨hb1, hbD⟩ := mem_Icc.mp hb
  obtain ⟨a, ha⟩ := hbdiv
  change x = b^2 * a at ha
  have hd : a ∣ x := ⟨b^2, ha.trans (Nat.mul_comm _ _)⟩
  have hf : ¬Squarefree a := by
    intro h
    have hle := Nat.le_of_dvd (Nat.radical_pos x) ((dvd_radical_iff h.isRadical hx.ne').mpr hd)
    exact hlarge.not_ge (ha.le.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hbD 2) hle))
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨p, hp, hpdiv⟩ := hf
  have hpr : p ≤ radical x := Nat.le_of_dvd (Nat.radical_pos x)
    ((dvd_radical_iff_of_irreducible hp hx.ne').mpr
      ((dvd_mul_right p p).trans (hpdiv.trans hd)))
  have hbpd : (b*p)^2 ∣ x := by
    rw [ha, mul_pow, pow_two p]
    exact Nat.mul_dvd_mul_left _ hpdiv
  have hbp : D < b*p := by
    by_contra! h
    have hp1 := (Nat.prime_iff.mpr (irreducible_iff_prime.mp hp)).one_lt
    have hb' : b < b*p := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp1 hb1
    exact hb'.not_ge (le_max' s _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hb1.trans hb'.le, h⟩, hbpd⟩))
  refine ⟨b*p, mem_Ioc.mpr ⟨hbp, (Nat.le_div_iff_mul_le hD).mpr ?_⟩, hbpd⟩
  calc
    _ ≤ (D * radical x) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul hbD hpr)
    _ = D^2 * radical x := by ring
    _ ≤ t := hr

private theorem telescope_step (t j : ℕ) (hj : 0 < j) :
    t / (j+1)^2 + t / (j+1) ≤ t / j := by
  let a := t / (j+1)^2
  let b := t / (j+1)
  have h : a * (j+1) ≤ b := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr
    rw [Nat.mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self _ _
  have g : b * (j+1) ≤ t := Nat.div_mul_le_self _ _
  change a + b ≤ _
  rw [Nat.mul_add, Nat.mul_one] at h g
  have h' : a * j ≤ b := by exact (Nat.le_add_right _ _).trans h
  have g' : b * j + b ≤ t := g
  apply (Nat.le_div_iff_mul_le hj).mpr
  rw [Nat.add_mul]
  exact (Nat.add_comm _ _).le.trans ((Nat.add_le_add_left h' _).trans g')

private theorem telescope_sum (t D k : ℕ) (hD : 0 < D) :
    (∑ j ∈ range k, (t / (D+j+1)^2 + 1)) + t / (D+k) ≤ k + t / D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← Nat.add_assoc D k 1]
    have := telescope_step t (D+k) (by omega)
    omega

private def bad (n t D : ℕ) :=
  (Ico D (t / D)).biUnion fun j =>
    (Icc (n+1) (n+t)).filter (fun m => (j+1)^2 ∣ m)

private theorem bad_card (n t D : ℕ) (hD : 0 < D) :
    (bad n t D).card ≤ 2 * (t / D - D) := by
  by_cases hu : D ≤ t / D
  · unfold bad
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ j ∈ Ico D (t / D), (t / (j+1)^2 + 1) := by
        apply sum_le_sum
        intro j _
        let r := (j+1)^2
        have hr : 0 < r := by unfold r; positivity
        have hk : t ≤ (t / r + 1) * r := by
          rw [Nat.mul_comm]
          exact (Nat.lt_mul_div_succ _ hr).le
        have hs : (Icc (n+1) (n+t)).filter (fun m => r ∣ m) ⊆
            (Icc 1 (t / r + 1)).image (fun k => (n/r + k)*r) := by
          intro m hm
          exact mem_image.mpr (next_multiple (mem_filter.mp hm).1 hr (mem_filter.mp hm).2 hk)
        exact (card_le_card hs).trans (card_image_le.trans (by simp [Nat.card_Icc, r]))
      _ ≤ _ := by
        rw [sum_Ico_eq_sum_range]
        have hs := telescope_sum t D (t / D - D) hD
        rw [Nat.add_sub_of_le hu] at hs
        have h := (Nat.le_div_iff_mul_le (hD.trans_le hu)).mpr
          (show D * (t / D) ≤ t by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
        omega
  · simp [bad, Ico_eq_empty_of_le (le_of_not_ge hu)]

noncomputable def decode (n t D : ℕ) (rk : ℕ × ℕ) : ℕ :=
  if D^2 * rk.1 ≤ t then rk.2 * rk.1
  else smoothComponent t ((n / rk.1 + rk.2) * rk.1)

theorem support_le_radicals (n t D : ℕ) (hD : 0 < D) :
    f n t ≤ (radicals n t).card * D^2 + 2 * (t / D - D) := by
  let pool := radicals n t ×ˢ Icc 1 (D^2)
  have h : (Icc (n+1) (n+t)).image (smoothComponent t) ⊆
      pool.image (decode n t D) ∪ (bad n t D).image (smoothComponent t) := by
    intro x hxin
    have hrad : radical x ∈ radicals n t := mem_image_of_mem _ hxin
    obtain ⟨m, hm, he⟩ := mem_image.mp hxin
    have hm0 : 0 < m := by have := (mem_Icc.mp hm).1; omega
    have hx : 0 < x := he ▸ label_pos hm0 t
    have hxm : x ∣ m := by
      obtain ⟨a, ha⟩ := split_label hm0 t
      exact ⟨_, ha.trans (by rw [he])⟩
    have hr : 0 < radical x := Nat.radical_pos x
    by_cases hsmall : D^2 * radical x ≤ t
    · by_cases hs : x ≤ D^2 * radical x
      · have hk : x / radical x ∈ Icc 1 (D^2) := by
          have hd : x / radical x * radical x = x := Nat.div_mul_cancel radical_dvd_self
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx radical_dvd_self) hr,
            Nat.le_of_mul_le_mul_right (hd.le.trans hs) hr⟩
        exact mem_union_left _ (mem_image.mpr ⟨(radical x, x / radical x),
          mem_product.mpr ⟨hrad, hk⟩, by simp [decode, hsmall, Nat.div_mul_cancel radical_dvd_self]⟩)
      · obtain ⟨d, hi, hd⟩ := square_cover hx hD hsmall (lt_of_not_ge hs)
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
        refine mem_union_right _ (mem_image.mpr ⟨m, mem_biUnion.mpr
          ⟨d-1, mem_Ico.mpr (by omega), mem_filter.mpr ⟨hm, ?_⟩⟩, he⟩)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
        exact hd.trans hxm
    · obtain ⟨k, hk, hmk⟩ := next_multiple hm hr (radical_dvd_self.trans hxm)
        (le_of_not_ge hsmall)
      exact mem_union_left _ (mem_image.mpr ⟨(radical x, k),
        mem_product.mpr ⟨hrad, hk⟩, by simp [decode, hsmall, hmk, he]⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ?_) (card_image_le.trans (bad_card n t D hD))))
  simp [pool, card_product, Nat.card_Icc]

theorem linear_iff_radicals :
    (∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, c * (t : ℝ) ≤ (f n t : ℝ)) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ n t : ℕ, c * (t : ℝ) ≤ ((radicals n t).card : ℝ)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨D, hD⟩ := exists_nat_gt (4 / c)
    have hd : 0 < (D : ℝ) := lt_trans (by positivity) hD
    have h4 : 4 < (D : ℝ) * c := (div_lt_iff₀ hc).mp hD
    have he : 2 / (D : ℝ) < c / 2 := (div_lt_iff₀ hd).mpr (by nlinarith)
    refine ⟨(c / 2) / D^2, by positivity, fun n t => ?_⟩
    have hb : (f n t : ℝ) ≤ ((radicals n t).card : ℝ) * (D : ℝ)^2 +
        2 * (↑(t / D) : ℝ) := by
      exact_mod_cast (support_le_radicals n t D (by exact_mod_cast hd)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)
    have hq : (↑(t / D) : ℝ) ≤ (t : ℝ) / D :=
      (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self t D)
    have he' : 2 * (↑(t / D) : ℝ) ≤ (c / 2) * t := by
      calc
        _ ≤ 2 * ((t : ℝ) / D) := by gcongr
        _ = 2 / (D : ℝ) * t := by ring
        _ ≤ _ := by gcongr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (D : ℝ)^2)]
    linarith [h n t]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun n t => (h n t).trans ?_⟩
    have hle : (radicals n t).card ≤ f n t := card_image_le
    exact_mod_cast hle

end Erdos461
