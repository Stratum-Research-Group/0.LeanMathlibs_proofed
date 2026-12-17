import Desingularization.LogResolution.IsometricExtensions.FiberSystemRestriction
import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {σ : Type} [Fintype σ] [DecidableEq σ]
  {B : IntermediateField k L} {y : σ → L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries σ P}

lemma jacobianAtOrigin_map {Q : Type u} [NormedField Q] (i : P →+* Q) (F : σ → MvPowerSeries σ P) :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => map i (F a)) = i (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin F) := by
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

theorem exists_isFiberSystem_map (hf : IsFiberSystem B y η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q] (i : P →ₐ[k] Q) (hi : Desingularization.LogResolution.FiberSystems.IsIsometric i) :
    ∃ Ψ' : L →ₐ[k] MvPowerSeries σ Q, (∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) ∧
      IsFiberSystem B y (i.comp η) Ψ' := by
  refine ⟨(mapAlgHom i).comp Ψ, fun h => rfl, ⟨⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩, ?_, ?_⟩⟩
  · rw [AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, hf.ctr.const]; rfl
  · rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgHom.comp_apply]
    show ‖i _‖ ≤ ‖i _‖
    rw [hi, hi]; exact hf.ctr.contr h I
  · rw [AlgHom.comp_apply, mapAlgHom_apply, hf.ctr.cst b hb, map_C]; rfl
  · show Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => map (i : P →+* Q) (Ψ (y a))) ≠ 0
    rw [jacobianAtOrigin_map]
    exact (map_ne_zero_iff _ (i : P →+* Q).injective).2 hf.et
  · intro Q' _ _ _ i' hi' σ' _ Ψ'' hctr
    obtain ⟨τ, hτ, hτe⟩ := hf.univ Q' (i'.comp i) (fun x => by
      rw [AlgHom.comp_apply, hi', hi]) σ' Ψ'' hctr
    refine ⟨τ, hτ, fun h => ?_⟩
    rw [hτe h, AlgHom.comp_apply, mapAlgHom_apply]
    congr 1

theorem isFiberSystem_of_isRelativePBasis {p : ℕ} [Fact p.Prime] [CharP k p] (hf : IsFiberSystem B y η Ψ) {y' : σ → L}
    (hrel' : IsRelativePBasis B y') : IsFiberSystem B y' η Ψ := by
  refine ⟨hf.ctr, ?_, hf.univ⟩
  intro h0
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin at h0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨l, tb, htb, hpb⟩ := hrel'
  haveI : CharP L p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k L
  haveI : CharP P p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k P
  have hτ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isPBasis_char_of_isPBasis p hpb
  have hz : ∀ x, linearDerivation Ψ c x = 0 := by
    refine Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.twistedDerivation_eq_zero_of_isPBasis p hτ η (linearDerivation Ψ c) (linearDerivation_mul Ψ η hf.ctr.const c) fun z => ?_
    rcases z with i | a
    · have hb : tb i ∈ B := by rw [htb]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      exact linearDerivation_eq_zero_of_eq_C Ψ c (hf.ctr.cst _ hb)
    · show linearDerivation Ψ c (y' a) = 0
      have := congrFun hMc a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [linearDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  apply hf.et
  unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc0, funext fun a => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hz (y a), linearDerivation_apply]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem norm_jacobianAtOrigin_le_and_isFiberSystem (hf : IsFiberSystem B y η Ψ) (Ψ' : L →ₐ[k] MvPowerSeries σ P) (hc : IsContractingPolydisc B η Ψ') :
    ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ' (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ (y a)‖ ∧
      (‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ' (y a)‖ → IsFiberSystem B y η Ψ') := by
  obtain ⟨τ, hτ, hτe⟩ := hf.univ P (AlgHom.id k P) (fun x => rfl) σ Ψ' (by rwa [AlgHom.id_comp])
  have hτe' : ∀ h, Ψ' h = subst τ (Ψ h) := fun h => by
    rw [hτe h]; congr 1
  have hτ1 : ∀ c, HasOrderAtLeast 1 (τ c) := fun c => hasOrderAtLeast_one_iff.2 (hτ c).2
  have hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ' (y a)) = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin τ := by
    simp only [hτe']; exact jacobianAtOrigin_subst _ τ hτ1
  have hτn : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin τ‖ ≤ 1 := norm_det_le_one _ (fun i j => (hτ i).1 _)
  have hpos : 0 < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ (y a)‖ := norm_pos_iff.2 hf.et
  refine ⟨?_, fun hge => ?_⟩
  · rw [hlin, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hτn
  have hτ1n : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin τ‖ = 1 := by
    refine le_antisymm hτn ?_
    rw [hlin, norm_mul] at hge
    exact (le_mul_iff_one_le_right hpos).1 hge
  refine ⟨hc, ?_, ?_⟩
  · rw [hlin]
    exact mul_ne_zero hf.et (fun h0 => by rw [h0, norm_zero] at hτ1n; exact zero_ne_one hτ1n)
  intro Q _ _ _ i hi σ' _ Ψ'' hctr
  obtain ⟨ρ, hρ, hρe⟩ := hf.univ Q i hi σ' Ψ'' hctr
  have hρ1 : ∀ c, HasOrderAtLeast 1 (ρ c) := fun c => hasOrderAtLeast_one_iff.2 (hρ c).2
  set E : σ → MvPowerSeries σ Q := fun c => map (i : P →+* Q) (τ c) with hEdef
  have hE0 : ∀ c, constantCoeff (E c) = 0 := fun c => by
    simp [hEdef, constantCoeff_map, (hτ c).2]
  set A : Matrix σ σ Q := Matrix.of fun c l => coeff (Finsupp.single l 1) (E c) with hAdef
  have hE1 : ∀ c l, coeff (Finsupp.single l 1) (E c) = A c l := fun _ _ => rfl
  have hdetA : ‖A.det‖ = 1 := by
    have : A.det = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin E := rfl
    rw [this, hEdef, jacobianAtOrigin_map, show ((i : P →+* Q) (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin τ)) = i (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin τ) from rfl, hi,
      hτ1n]
  have hEint : ∀ c, CoeffNormLeOne (E c) := fun c I => by
    rw [hEdef]; simp only [coeff_map]
    show ‖i _‖ ≤ 1
    rw [hi]; exact (hτ c).1 I
  have hAint : ∀ c l, ‖A c l‖ ≤ 1 := fun c l => hEint c _
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 (fun h0 => by
    rw [h0, norm_zero] at hdetA; exact zero_ne_one hdetA))
  obtain ⟨hG1, -, hGr⟩ := formalInverse_spec hE0 hE1 hAB
  have hGint := coeffNormLeOne_formalInverse hE0 hE1 hEint (norm_inv_apply_le_one A hAint hdetA)
  have hE1' : ∀ c, HasOrderAtLeast 1 (E c) := fun c => hasOrderAtLeast_one_iff.2 (hE0 c)
  refine ⟨fun c => subst ρ (formalInverse E A A⁻¹ c), fun c => ⟨coeffNormLeOne_subst hρ1 (fun d => (hρ d).1)
    (hGint c), hasOrderAtLeast_one_iff.1 (hasOrderAtLeast_subst hρ1 _ (hG1 c))⟩, fun h => ?_⟩
  have hρ'1 : ∀ c, HasOrderAtLeast 1 (subst ρ (formalInverse E A A⁻¹ c)) := fun c => hasOrderAtLeast_subst hρ1 _ (hG1 c)
  have hsub : ∀ c, subst (fun d => subst ρ (formalInverse E A A⁻¹ d)) (E c) = ρ c := fun c => by
    rw [← subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hG1) (hasSubst_of_hasOrderAtLeast_one hρ1), hGr,
      subst_X (hasSubst_of_hasOrderAtLeast_one hρ1)]
  rw [hρe h, hτe' h, map_subst (hasSubst_of_hasOrderAtLeast_one hτ1),
    subst_comp_subst_apply (hasSubst_of_hasOrderAtLeast_one hE1') (hasSubst_of_hasOrderAtLeast_one hρ'1)]
  congr 1
  funext c
  exact (hsub c).symm

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
