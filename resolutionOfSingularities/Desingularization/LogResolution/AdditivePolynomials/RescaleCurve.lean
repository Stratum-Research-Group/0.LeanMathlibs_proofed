import Desingularization.LogResolution.AdditivePolynomials.OneParameterSubgroup
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem coeff_eq_zero_of_not_dvd_of_coeff_one_eq_zero {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsOneParameterSubgroup c) (h1 : c.map (fun f => f.coeff 1) = 0) :
    ∀ n, ¬ p ∣ n → c.map (fun f => f.coeff n) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
    ⟨n - 1, by have : n ≠ 0 := fun h => hn (h ▸ dvd_zero p); omega⟩
  have := hc.2 k 1
  rw [h1, Matrix.mul_zero, Nat.choose_succ_self_right] at this
  have hne : ((k + 1 : ℕ) : F) ≠ 0 := by
    rw [← map_natCast T]; intro h; apply hn
    exact (CharP.cast_eq_zero_iff κ p _).mp ((map_eq_zero T).mp h)
  exact (smul_eq_zero.mp this.symm).resolve_left hne

theorem eq_one_of_map_coeff_one_eq_zero {p : ℕ} [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J) (EB : ReducedEchelonBasis J) {F : Type u} [Field F]
    [Infinite F] (T : κ →+* F) (hT : IsSeparableHom p T) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (h1 : c.map (fun f => f.coeff 1) = 0) : c = 1 := by
  have hz := coeff_eq_zero_of_not_dvd_of_coeff_one_eq_zero T (isOneParameterSubgroup_of_isCurveOfLevelDegree S EB T hT hc) h1
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp2 : 2 ≤ p := hp.out.two_le
  let ex : Polynomial F →+* Polynomial F := (Polynomial.expand F p).toRingHom
  let c₁ := c.map (Polynomial.contract p)
  have hec : ∀ a l, Polynomial.expand F p (Polynomial.contract p (c a l)) = c a l := by
    intro a l; ext n
    rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hp0), Polynomial.coeff_contract hp0]
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · have := congrFun (congrFun (hz n h) a) l; simpa using this.symm
  have hcm : c₁.map ex = c := Matrix.ext fun a l => by simp [c₁, ex, hec]
  have hst : MemUnitriangularStabilizer (Polynomial.C.comp T) J c₁ := by
    apply memUnitriangularStabilizer_of_map_of_injective EB _ ex (Polynomial.expand_injective (Nat.pos_of_ne_zero hp0))
    have : ex.comp (Polynomial.C.comp T) = Polynomial.C.comp T := RingHom.ext fun x => by simp [ex]
    rw [this, hcm]; exact hc.1
  have h0 : c₁.map (fun f => f.coeff 0) = 1 := by
    rw [← hc.2.1]; ext a l; simp [c₁, Polynomial.coeff_contract hp0]
  have hcz : Polynomial.contract p (0 : Polynomial F) = 0 := by
    ext n; simp [Polynomial.coeff_contract hp0]
  have hl : IsLevelAtLeast S.r c₁ := fun a l h h' => by simp [c₁, hc.2.2.1 a l h h', hcz]
  have hd : NatDegreeSubdiagonalLE S.r (S.d - 1) c₁ := by
    intro a l h
    have h1 := hc.2.2.2 a l h
    rw [← hec a l, Polynomial.natDegree_expand] at h1
    have := Nat.mul_le_mul_left (Polynomial.contract p (c a l)).natDegree hp2
    have hd1 := S.hd
    show (Polynomial.contract p (c a l)).natDegree ≤ S.d - 1
    omega
  have := S.G2 F T hT c₁ hst h0 hl hd
  rw [← hcm, this, Matrix.map_one ex (map_zero ex) (map_one ex)]

noncomputable def rescaleX {F : Type u} [CommRing F] (t : F) : Polynomial F →+* Polynomial F :=
  Polynomial.compRingHom (Polynomial.C t * Polynomial.X)

theorem coeff_rescaleX {F : Type u} [CommRing F] (t : F) (f : Polynomial F) (n : ℕ) :
    (rescaleX t f).coeff n = t ^ n * f.coeff n := by
  simp [rescaleX, Polynomial.comp_C_mul_X_coeff]; ring

theorem isCurveOfLevelDegree_map_rescaleX {p : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)} (S : StabilizerCurveLevelData p J)
    {F : Type u} [Field F] (T : κ →+* F) {c : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hc : IsCurveOfLevelDegree S T c) (t : F) : IsCurveOfLevelDegree S T (c.map (rescaleX t)) := by
  refine ⟨memUnitriangularStabilizer_map_of_comp_C T _ (RingHom.ext fun a => by simp [rescaleX]) hc.1, ?_, isLevelAtLeast_map _ hc.2.2.1, ?_⟩
  · rw [← hc.2.1]; ext a l; simp [coeff_rescaleX]
  · intro a l h
    have h1 := hc.2.2.2 a l h
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at h1 ⊢
    intro N hN; simp [coeff_rescaleX, h1 N hN]

theorem map_coeff_map_rescaleX {F : Type u} [CommRing F] (t : F) (c : Matrix (Fin m) (Fin m) (Polynomial F))
    (k : ℕ) : (c.map (rescaleX t)).map (fun f => f.coeff k) = t ^ k • c.map (fun f => f.coeff k) := by
  ext a l; simp [coeff_rescaleX]

theorem map_coeff_one_mul {F : Type u} [CommRing F] (g h : Matrix (Fin m) (Fin m) (Polynomial F)) :
    (g * h).map (fun f => f.coeff 1) = g.map (fun f => f.coeff 0) * h.map (fun f => f.coeff 1) +
      g.map (fun f => f.coeff 1) * h.map (fun f => f.coeff 0) := by
  ext a l
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem map_coeff_one_mul_of_coeff_zero_eq_one {F : Type u} [CommRing F] {g h : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hg : g.map (fun f => f.coeff 0) = 1) (hh : h.map (fun f => f.coeff 0) = 1) :
    (g * h).map (fun f => f.coeff 1) = g.map (fun f => f.coeff 1) + h.map (fun f => f.coeff 1) := by
  rw [map_coeff_one_mul, hg, hh, Matrix.one_mul, Matrix.mul_one, add_comm]

theorem map_coeff_one_inv_eq_neg {F : Type u} [CommRing F] {g : Matrix (Fin m) (Fin m) (Polynomial F)}
    (hg : IsLowerUnitriangular g) (h0 : g.map (fun f => f.coeff 0) = 1) :
    (g⁻¹).map (fun f => f.coeff 1) = - g.map (fun f => f.coeff 1) := by
  have hi0 : (g⁻¹).map (fun f => f.coeff 0) = 1 := by rw [map_coeff_zero_inv hg, h0, inv_one]
  have := map_coeff_one_mul_of_coeff_zero_eq_one h0 hi0
  rw [mul_inv_eq_one_of_isLowerUnitriangular hg] at this
  have h1 : (1 : Matrix (Fin m) (Fin m) (Polynomial F)).map (fun f => f.coeff 1) = 0 := by
    ext a l; by_cases h : a = l <;> simp [Matrix.one_apply, h, Polynomial.coeff_one]
  rw [h1] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem map_coeff_map_C_mul_mul_map_C {F : Type u} [CommRing F] (P Q : Matrix (Fin m) (Fin m) F)
    (c : Matrix (Fin m) (Fin m) (Polynomial F)) (k : ℕ) :
    ((P.map Polynomial.C) * c * (Q.map Polynomial.C)).map (fun f => f.coeff k) =
      P * c.map (fun f => f.coeff k) * Q := by
  ext a l
  simp [Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    Finset.sum_mul]

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
