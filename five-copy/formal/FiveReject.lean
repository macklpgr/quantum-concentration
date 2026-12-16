import FiveBranches

/-! Stabilizer inputs have no accepted amplitude. -/
noncomputable section
namespace Five
open Finset
variable {n : ℕ}

lemma eigen_translate {g : State n} {u : Point n} {j : K} (he : weyl u g = phase j • g)
    (x : V n) : g (x+u.1) = phase (pair u.2 x + 3*pair u.2 u.1 - j)*g x := by
  have h := congrFun he (x+u.1)
  simp only [weyl,add_sub_cancel_right,Pi.smul_apply,smul_eq_mul,pair_add'] at h
  have hz : phase j ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply mul_left_cancel₀ hz
  rw [← h, ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  linear_combination -(pair u.2 u.1)*five_zero

lemma eigen_translate_slope {g : State n} {u : Point n} {j : K}
    (he : weyl u g = phase j • g) (x : V n) (t : K) :
    g (x + t • u.1) = phase (t * pair u.2 x + 3*t^2*pair u.2 u.1 - t*j)*g x := by
  have iter (k : ℕ) : g (x + (k:K) • u.1) =
      phase ((k:K) * pair u.2 x + 3*(k:K)^2*pair u.2 u.1 - (k:K)*j)*g x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,eigen_translate he,ih,← mul_assoc,
        ← AddChar.map_add_eq_mul,pair_add',pair_smul']
      congr 2
      linear_combination -((k:K) * pair u.2 u.1) * five_zero
  simpa only [ZMod.natCast_zmod_val] using iter t.val

lemma eigen_raw0 {g : State n} {u : Point n} {j : K} (he : weyl u g = phase j • g)
    (c r z v x : V n) :
    raw g (x+u.1) v z r c = phase (pair u.2 c) * raw g x v z r c := by
  have a (y w : V n) : y + u.1 + w = y+w+u.1 := by ac_rfl
  unfold raw
  simp only [a,eigen_translate he]
  conv_lhs => simp only [mul_mul_mul_comm (phase _) _ (phase _), ← AddChar.map_add_eq_mul]
  congr 2
  simp only [pair_add',pair_smul']
  linear_combination (pair u.2 x+2*pair u.2 v+2*pair u.2 z+pair u.2 r+
    3*pair u.2 u.1-j)*five_zero

lemma eigen_raw1 {g : State n} {u : Point n} {j : K} (he : weyl u g = phase j • g)
    (c r z v x : V n) :
    raw g x (v+u.1) z r c = phase (pair u.2 (-r-c)) * raw g x v z r c := by
  have a (y w d : V n) : y + d + w = y+w+d := by ac_rfl
  have ha (t : K) (y : V n) : x + t • (v+u.1) + y = x+t • v+y+t • u.1 := by
    rw [smul_add]; ac_rfl
  unfold raw
  rw [← add_assoc x v, eigen_translate he, ha 2, eigen_translate_slope he,ha 3,
    a _ _ ((3:K) • u.1),eigen_translate_slope he,ha 4,a _ _ ((4:K) • u.1),
    a _ _ ((4:K) • u.1), eigen_translate_slope he]
  conv_lhs =>
    rw [mul_left_comm (g x)]
    simp only [mul_mul_mul_comm (phase _) _ (phase _), ← AddChar.map_add_eq_mul]
  congr 2
  simp only [pair_add',pair_smul',pair_sub',pair_neg']
  linear_combination (2*pair u.2 x+6*pair u.2 v+7*pair u.2 z+4*pair u.2 r+pair u.2 c+
    18*pair u.2 u.1-2*j)*five_zero

lemma detect_phase {x : K} {z : ℂ} (hz : z ≠ 0) (h : z = phase x * z) : x = 0 := by
  by_contra hx
  have he : phase x = 1 := mul_right_cancel₀ hz (by rw [one_mul]; exact h.symm)
  have hl := chord x hx
  norm_num [he] at hl

theorem rejected {g : State n} (hg : stabilizer g)
    {c r z a b : V n} (hne : fourier phase g c r z a b ≠ 0) :
    score c r a b = 0 := by
  obtain ⟨_,L,h,he⟩ := hg
  rw [← read_score]
  apply h.iso
  · apply (h _).mpr
    intro u hu
    obtain ⟨j,hj⟩ := he u hu
    apply detect_phase hne
    unfold fourier
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight u.1)]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight, eigen_raw0 hj,pair_add',labelS,bracket,pair_neg,
      ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · apply (h _).mpr
    intro u hu
    obtain ⟨j,hj⟩ := he u hu
    apply detect_phase hne
    unfold fourier
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight u.1)]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight, eigen_raw1 hj,pair_add',labelH,bracket,pair_neg,
      ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring

theorem stab_reject {g : State n} (hg : stabilizer g) : success g = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨c,r,z,b,a⟩ _
  simp only [first,second,read_score,mass]
  by_cases h : fourier phase g c r z a b = 0
  · simp [h]
  simp [rejected hg h]

#print axioms stab_reject
end Five
