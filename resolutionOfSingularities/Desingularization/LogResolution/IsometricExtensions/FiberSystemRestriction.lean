import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesJacobian
import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
  {η : L →ₐ[k] P} {Φ : L →ₐ[k] MvPowerSeries (Fin n) P}

theorem exists_isFiberSystem_restrictToFiber [CharP k p] (hVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (j : ℕ) (b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → L) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → L)
    (hrel : IsRelativePBasis (⊥ : IntermediateField k L) (Sum.elim b y))
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (b m))) :
    ∃ Ψ : L →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P, (∀ h, Ψ h = restrictToFiber (j := j) (Φ h)) ∧
      IsFiberSystem (IntermediateField.adjoin k (Set.range b)) y η Ψ := by
  classical
  let e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _
  let Ψ : L →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := ((killCompl (R := P) e).restrictScalars k).comp Φ
  have hΨ : ∀ h, Ψ h = killCompl e (Φ h) := fun h => rfl
  have hfib : ∀ h, Ψ h = restrictToFiber (j := j) (Φ h) := fun h => by
    ext I; rw [hΨ, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]; rfl
  have hΨc : ∀ h, constantCoeff (Ψ h) = η h := fun h => by
    rw [← coeff_zero_eq_constantCoeff_apply, hΨ, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hVC.const]
  have hcoef1 : ∀ (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) h, coeff (Finsupp.single v 1) (Ψ h) =
      coeff (Finsupp.single (v : Fin n) 1) (Φ h) := fun v h => by
    rw [hΨ, coeff_killCompl, Finsupp.embDomain_single]; rfl
  have hΨb : ∀ i, Ψ (b i) = C (η (b i)) := fun i => by
    ext I
    rw [hΨ, coeff_killCompl, coeff_C]
    split_ifs with hI
    · subst hI; rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, hVC.const]
    · by_contra hne
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hI
      have := hb i _ hne (e v) (by rw [Finsupp.support_embDomain]; exact Finset.mem_map_of_mem e hv)
      have h2 := v.2
      simp only [Set.mem_ofPred_eq] at this
      exact absurd this (by simp [e]; omega)
  obtain ⟨l, tb, htb, hpb⟩ := hrel
  haveI : CharP L p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k L
  haveI : CharP P p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k P
  have hτ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isPBasis_char_of_isPBasis p hpb
  have htbot : ∀ i, tb i ∈ (⊥ : IntermediateField k L) := fun i => by
    have : tb i ∈ IntermediateField.adjoin k (Set.range tb) := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
    rwa [← htb] at this
  have hTC : ∀ z, Sum.elim tb (Sum.elim b y) z ∈ Set.range y ∨
      Sum.elim tb (Sum.elim b y) z ∈ (⊥ : IntermediateField k L) ∨
      ∃ i, Sum.elim tb (Sum.elim b y) z = b i := by
    intro z
    rcases z with i | i | a
    · exact Or.inr (Or.inl (htbot i))
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · exact Or.inl ⟨a, rfl⟩
  have hgenΨ : ∀ v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      ∀ v', ∑ s, a s * coeff (Finsupp.single v' 1) (Ψ (h s)) = if v' = v then 1 else 0 := by
    intro v
    obtain ⟨r, h, a, hh⟩ := exists_sum_mul_coeff_single_eq_ite hVC (v : Fin n)
    refine ⟨r, h, a, fun v' => ?_⟩
    simp only [hcoef1, hh, Subtype.val_inj]
  have het : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0 := by
    intro h0
    unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin at h0
    obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc0
    refine Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.eq_zero_of_linearDerivation_isPBasis_eq_zero p Ψ η hΨc hτ hgenΨ c fun z => ?_
    rcases hTC z with ⟨a, ha⟩ | hbot | ⟨i, hi⟩
    · rw [← ha]
      have := congrFun hMc a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [linearDerivation_apply, ← this]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    · exact linearDerivation_eq_zero_of_eq_C Ψ c (eq_C_of_mem_bot Ψ η hbot)
    · rw [hi]; exact linearDerivation_eq_zero_of_eq_C Ψ c (hΨb i)
  let Ck : P →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
    AlgHom.mk (C : P →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P) (fun c => (MvPowerSeries.algebraMap_apply).symm)
  have hcst : ∀ x ∈ IntermediateField.adjoin k (Set.range b), Ψ x = C (η x) := by
    intro x hx
    exact eq_on_adjoin_of_eq_on Ψ (Ck.comp η) (Set.range b) (by rintro _ ⟨i, rfl⟩; exact hΨb i) x hx
  refine ⟨Ψ, hfib, ?_⟩
  refine ⟨⟨hΨc, fun h I => ?_, hcst⟩, het, ?_⟩
  · rw [hΨ, coeff_killCompl]; exact hVC.contr h _
  · intro Q _ _ _ i hi σ' _ Ψ' hctr
    haveI : CharP Q p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k Q
    obtain ⟨ρ, hρ1, hρ⟩ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.exists_subst_eq_of_isPBasis p Ψ η hΨc y het _ hτ Q i Ψ'
      (fun h => hctr.const h)
      (fun z => by
        rcases hTC z with hr | hbot | ⟨i', hi'⟩
        · exact Or.inl hr
        · exact Or.inr ⟨eq_C_of_mem_bot Ψ η hbot, hctr.cst _ (bot_le (a := IntermediateField.adjoin k
            (Set.range b)) hbot)⟩
        · rw [hi']
          exact Or.inr ⟨hΨb i', hctr.cst _ (IntermediateField.subset_adjoin k _ ⟨i', rfl⟩)⟩)
    refine ⟨ρ, fun v => ⟨coeffNormLeOne_of_contracting Ψ η Q i hi ρ hρ1 Ψ' hρ
      (fun h I => (hctr.contr h I).trans (le_of_eq (hi _))) v (fun d c hc => ?_),
      hasOrderAtLeast_one_iff.1 (hρ1 v)⟩, hρ⟩
    obtain ⟨r, h, a, ha, hord⟩ := exists_hasOrderAtLeast_X_sub_sum hVC (v : Fin n) d c hc
    refine ⟨r, h, a, ha, ?_⟩
    have := hasOrderAtLeast_killCompl e hord
    have hx : (X (v : Fin n) : MvPowerSeries (Fin n) P) = X (e v) := rfl
    rwa [map_sub, map_sum, hx, killCompl_X] at this

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
