import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
open Matrix

theorem exists_vecMul_eq_sub_and_norm_le_of_orthonormal {P : Type u} [NormedField P] (E : Subfield P) {m : ℕ} (M : Matrix (Fin m) (Fin m) E)
    (hdet : IsUnit M.det) (x y : Fin m → P) (hx : ∀ a, x a = ∑ l, ((M a l : E) : P) * y l)
    (horth : ∀ c : Fin m → E, ∀ a, ‖((c a : E) : P)‖ ≤ ‖∑ b, ((c b : E) : P) * x b‖)
    (β : Fin m → E) (sg : E) (o : Fin m) (hy0 : y o = 1) (ρ : ℝ)
    (hss : ‖∑ l, ((β l : E) : P) * y l - (sg : P)‖ ≤ ρ) :
    ∃ ζ : Fin m → E, (∀ l, ∑ a, ζ a * M a l = β l - if l = o then sg else 0) ∧
      ∀ a, ‖((ζ a : E) : P)‖ ≤ ρ := by
  set w : Fin m → E := fun l => β l - if l = o then sg else 0 with hw
  have hζ : ∀ l, ∑ a, (w ᵥ* M⁻¹) a * M a l = w l := fun l => by
    have h : w ᵥ* M⁻¹ ᵥ* M = w := by rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
    simpa only [vecMul, dotProduct] using congrFun h l
  refine ⟨w ᵥ* M⁻¹, hζ, fun a => ?_⟩
  have hc : ∀ l, ∑ b, (((w ᵥ* M⁻¹) b : E) : P) * ((M b l : E) : P) = ((w l : E) : P) := fun l => by
    have := congrArg E.subtype (hζ l)
    simpa [map_sum] using this
  have hsum : ∑ b, (((w ᵥ* M⁻¹) b : E) : P) * x b = ∑ l, ((β l : E) : P) * y l - (sg : P) := by
    simp only [hx, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hc, hw]
    have : ∀ l, (((β l - if l = o then sg else 0 : E)) : P) * y l =
        ((β l : E) : P) * y l - if l = o then (sg : P) * y o else 0 := fun l => by
      split_ifs with h <;> simp [h, sub_mul]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hy0, mul_one]
  calc ‖(((w ᵥ* M⁻¹) a : E) : P)‖ ≤ ‖∑ b, (((w ᵥ* M⁻¹) b : E) : P) * x b‖ := horth _ a
    _ = ‖∑ l, ((β l : E) : P) * y l - (sg : P)‖ := by rw [hsum]
    _ ≤ ρ := hss

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n n' j : ℕ}

theorem exists_norm_le_groundRadius_vecMul_frameMatrix_eq (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j) (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame T) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F) :
    ∃ ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → T.K',
      (∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ) ∧
      ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
        Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → T.K') = Matrix.vecMul (ze b) Δ.Fr.M := by
  classical
  set E := T.K' with hE
  have hm := Δ.Fr.m_pos
  set o : Fin Δ.Fr.m := ⟨0, hm⟩ with ho
  set x' : Fin Δ.Fr.m → P := fun a => F.x (Fin.cast Δ.em a) with hx'
  set y' : Fin Δ.Fr.m → P := fun l => η (F.h (Fin.cast Δ.em l)) with hy'
  have hx : ∀ a, x' a = ∑ l, ((Δ.Fr.M a l : E) : P) * y' l := fun a => by
    simp only [hx', hy', F.x_eq, Δ.M_eq]
    exact (Fin.sum_congr' (fun l => F.A (Fin.cast Δ.em a) l * η (F.h l)) Δ.em).symm
  have horth : ∀ c : Fin Δ.Fr.m → E, ∀ a, ‖((c a : E) : P)‖ ≤ ‖∑ b, ((c b : E) : P) * x' b‖ := by
    intro c a
    have h := F.orth (fun a' => ((c (Fin.cast Δ.em.symm a') : E) : P)) (fun _ => (c _).2) (Fin.cast Δ.em a)
    have hs : ∑ b : Fin F.M, ((c (Fin.cast Δ.em.symm b) : E) : P) * F.x b = ∑ b, ((c b : E) : P) * x' b := by
      rw [← Fin.sum_congr' _ Δ.em]
      simp [hx']
    rw [hs] at h
    simpa using h
  have hy0 : y' o = 1 := by
    obtain ⟨a0, ha0, h1⟩ := F.one
    have : Fin.cast Δ.em o = a0 := Fin.ext (by simp [ho, ha0])
    simp only [hy', this, h1, map_one]
  have hdet : IsUnit Δ.Fr.M.det := by
    have hlt : Δ.Fr.M.IsLowerTriangular := fun a l hal => Δ.Fr.tri a l (by simpa using hal)
    rw [Matrix.det_of_isLowerTriangular _ hlt, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (Δ.Fr.diag a).2
  have key : ∀ b, ∃ ζ : Fin Δ.Fr.m → E,
      (∀ l, ∑ a, ζ a * Δ.Fr.M a l = Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → E)) (fun r => Δ.Fr.a r)
        (Δ.Fr.ssIdx b) l - if l = o then Δ.Fr.al (Δ.Fr.ss b) else 0) ∧ ∀ a, ‖((ζ a : E) : P)‖ ≤ Δ.Fr.ρ := by
    intro b
    set b' := Fin.cast Δ.e''_eq b with hb'
    have hssF : Δ.Fr.ss b = T.an.ss b' := by
      have := Δ.ss_eq b'
      simpa [hb'] using this
    set β := Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → E)) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) with hβd
    have hβy : ∑ l, ((β l : E) : P) * y' l = η ((T.an.ss b' : _) : K) := by
      have hid := Δ.ss_idx b
      rcases hI : Δ.Fr.ssIdx b with l0 | r
      · rw [hI] at hid
        simp only [Sum.map_inl, Sum.elim_inl] at hid
        simp only [hβd, hI, Sum.elim_inl]
        rw [← hid, Finset.sum_eq_single l0 (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
        simp [hy']
      · rw [hI] at hid
        simp only [Sum.map_inr, Sum.elim_inr] at hid
        simp only [hβd, hI, Sum.elim_inr]
        rw [← hid, F.a_eq]
        simp only [hy', Δ.a_eq]
        exact Fin.sum_congr' (fun l => F.a (Fin.cast Δ.M1_eq r) l * η (F.h l)) Δ.em
    have hss : ‖∑ l, ((β l : E) : P) * y' l - ((Δ.Fr.al (Δ.Fr.ss b) : E) : P)‖ ≤ Δ.Fr.ρ := by
      rw [hβy, hssF, Δ.al_eq, Δ.rho_eq]
      simpa using T.an.al_ss b'
    exact exists_vecMul_eq_sub_and_norm_le_of_orthonormal E Δ.Fr.M hdet x' y' hx horth β (Δ.Fr.al (Δ.Fr.ss b)) o hy0 _ hss
  choose ze hze hzeb using key
  refine ⟨ze, fun b l => hzeb b l, fun b => ?_⟩
  funext l
  rw [Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.smul_apply, hze b l]
  simp only [ho, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all [mul_comm]

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem existsSmallFrameCoordsAtFlatLevels : ExistsSmallFrameCoordsAtFlatLevels.{u} p k := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hk F Δ hW
  exact exists_norm_le_groundRadius_vecMul_frameMatrix_eq Y.T.toUltrametricSetting F Δ

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
