import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowBounds
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiberSubConstant
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.UniformizationStates.TangentModels
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisRingEquiv
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PosCoeffNormBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ThickLocalUniformization

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

variable {k p}

theorem exists_pow_pow_mem_subground {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j + 1 ≤ n} (Y : DescentLevel p η t (j + 1) hj .flat) :
    ∀ m : Fin n, max j Y.sF ≤ (m : ℕ) → (m : ℕ) < Y.sF + Y.eF → (m : ℕ) ≠ j →
      ∃ q : ℕ, t m ^ p ^ q ∈ Y.T.an.kst := by
  intro m h1 h2 h3
  have hge : max (j + 1) Y.sF ≤ (m : ℕ) := by
    rcases le_total Y.sF j with h | h
    · have : max j Y.sF = j := max_eq_left h
      rw [this] at h1
      exact max_le (by omega) (by omega)
    · have : max j Y.sF = Y.sF := max_eq_right h
      rw [this] at h1
      exact max_le (by omega) h1
  have hb : (m : ℕ) - max (j + 1) Y.sF < Y.T.an.e'' := by
    rw [Y.e''_eq]; omega
  obtain ⟨m', hm', hss⟩ := Y.ss_eq ⟨(m : ℕ) - max (j + 1) Y.sF, hb⟩
  have hmm : m' = m := Fin.ext (by simp only at hm'; omega)
  subst hmm
  exact ⟨Y.T.an.a, by rw [← hss]; exact (Y.T.an.ss _).2⟩

variable (k p)

theorem fiberSystemCloseToConstantAtFlowStartOfWound_of_flowMovesApproxHomBounded (hH : FiberSystemCloseToConstantAtFlowStart k p) (hA : FlowMovesApproxHomBounded k p) (hL : NormSlopeLtOneOfRemovedCoord k p) : FiberSystemCloseToConstantAtFlowStartOfWound k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hO hW W Z y Ψ l hGroundFieldMem hIL
  obtain ⟨ρ₃, hρ₃, hbd⟩ := hA K P v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hO hW W
  have hlam := hL K P v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hO hW W
  exact hH K P v G η n t s e' j hj hη hFr hsj Y hs he hkap W Z y Ψ l Y.sF Y.eF Y.T.an.kst Y.T.an.al Y.T.an.ρ0 ρ₃
    Y.T.an.ρ0_lt hρ₃ (fun c => Y.T.an.al_lnk c) hbd (exists_pow_pow_mem_subground Y) hlam hGroundFieldMem hIL

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstant Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition in
theorem fiberCloseToConstantOfRelativePBasis_of_fiberSystemEqSubstRestrictToFiber [CharP k p] (hL : FiberSystemEqSubstRestrictToFiber k p) : FiberCloseToConstantOfRelativePBasis k p := by
  intro K P _ _ _ _ _ v G η h1 h2 h3 h4 n t s e' j hj S y Ψ hF hsj hB hRS hFib hH
  obtain ⟨c, hc, hciso, hΨ⟩ := hL K P v G η h1 h2 h3 h4 n t s e' j hj S y Ψ hF hsj hB hRS hFib
  obtain ⟨ρ, hρ, hP⟩ := hH
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  refine ⟨max ρ 0, max_lt hρ one_pos, fun b hb hbe hjb => ?_⟩
  have hc0 : ∀ l, constantCoeff (c l) = 0 := fun l => (hc l).2
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  set x := t ⟨s + b, hb⟩ with hx
  have key := hP ⟨s + b, hb⟩ (max_le hjb (Nat.le_add_right s b)) (by simp; omega)
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ x - C (η x)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖η x‖, fun I => hFib.ctr.contr _ I⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hz : subst c (fiberSubConstant S ⟨_, S.pow_mem x⟩) = Ψ (x ^ p ^ S.a) - C (η (x ^ p ^ S.a)) := by
    rw [fiberSubConstant, ← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C, ← hΨ]
    all_goals rfl
  show Desingularization.NonarchimedeanAnalysis.supNorm (fiberSubConstant S ⟨_, S.pow_mem x⟩) ≤ max ρ 0
  rw [← hciso _ (hasBoundedCoeffs_fiberSubConstant S _), hz, algHom_sub_C_pow_char_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hbd]
  have h0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (Ψ x - C (η x))
  exact (pow_le_of_le_one h0 (key.trans hρ.le) (pow_pos hp _).ne').trans (key.trans (le_max_left _ _))

theorem anchorFlowCoeff_of_anchorStart_of_movingCoordMem (hA : FlowMovesApproxHomBounded k p) (hLay : LastCoordMemExactBasis k p) : NormSlopeLtOneOfRemovedCoord k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hO hW W hmax hlt
  have hsj' : Y.sF ≤ j := le_of_max_le_right hmax
  obtain ⟨i, hi⟩ := hLay K P v G η n t s e' j hj hη hFr hsj Y hs he hkap hsj' hlt
  obtain ⟨ρ₃, hρ₃, hbd⟩ := hA K P v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hO hW W
  have hal : ((Y.T.an.al (Y.T.an.s0 i) : Y.T.K') : P) = η (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) := by
    rw [Y.T.an.al_s0 i, ← hi]; rfl
  have hmv := W.mv (Y.T.an.al (Y.T.an.s0 i)) hal
  have h1 := hbd (Y.T.an.s0 i) 1 one_pos
  rw [hmv] at h1
  simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one,
    one_ne_zero, if_false, zero_add] at h1
  exact lt_of_le_of_lt h1 hρ₃

theorem leafStep_of_leaf_of_anchorStart_of_movingCoordMem (hH : FiberSystemCloseToConstantAtFlowStart k p) (hA : FlowMovesApproxHomBounded k p) (hLay : LastCoordMemExactBasis k p) : FiberSystemCloseToConstantAtFlowStartOfWound k p :=
  fiberSystemCloseToConstantAtFlowStartOfWound_of_flowMovesApproxHomBounded k p hH hA (anchorFlowCoeff_of_anchorStart_of_movingCoordMem k p hA hLay)

section
variable {k}
variable {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y}

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition in
theorem startEmbedding_eq_of_flow_eq_C (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) :
    Z.κ x = Z.E.i x := by
  have hmem : Z.E.i (x : P) ∈ Z.N₀ := by
    rw [Z.N₀_eq]; exact ⟨(x : P), Y.T.le₂ x.2, rfl⟩
  let c : Z.N₀ := ⟨Z.E.i x, hmem⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c⟩
  have h1 := Z.κ_eq x f (fun m => by
    rw [hx]
    rcases m with _ | m
    · simp [f, c]
    · simp [f, c, PowerSeries.coeff_C])
  rw [h1]; exact Z.Z.cst c f rfl

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition in
theorem norm_startEmbedding_sub_le (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (x : Y.T.K') {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ m, 0 < m → ‖PowerSeries.coeff m (W.ψ x)‖ ≤ ρ) :
    ‖Z.κ x - Z.E.i x‖ ≤ ρ := by
  have hmem : ∀ m, (-1 : Z.E.Q) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) ∈ Z.N₀ := fun m => by
    rw [show (-1 : Z.E.Q) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P) =
      Z.E.i ((-1) ^ m * ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)) by simp, Z.N₀_eq]
    exact Subfield.mem_map.2 ⟨_, Y.T.le₂ (Y.T.K'.mul_mem (Y.T.K'.pow_mem (Y.T.K'.neg_mem Y.T.K'.one_mem) m)
      (PowerSeries.coeff m (W.ψ x)).2), rfl⟩
  have hcoeff : ∀ (g : ℕ → Z.N₀) (I : Unit →₀ ℕ), MvPowerSeries.coeff I (PowerSeries.mk g) = g (I ()) :=
    fun _ _ => rfl
  let F : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.mk fun m => ⟨_, hmem m⟩, ⟨‖x‖, fun I => by
    rw [hcoeff]
    show ‖(-1 : Z.E.Q) ^ I () * Z.E.i _‖ ≤ _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact W.le x (I ())⟩⟩
  have hκ : Z.κ x = Z.Z.ζ F := Z.κ_eq x F fun m => by simp [F, PowerSeries.coeff_mk]
  have hcm : Z.E.i (x : P) ∈ Z.N₀ := by
    rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨(x : P), Y.T.le₂ x.2, rfl⟩
  let c : Z.N₀ := ⟨Z.E.i x, hcm⟩
  let Cc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c⟩
  have hC : Z.Z.ζ Cc = Z.E.i x := Z.Z.cst c Cc rfl
  let D : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨F.1 - Cc.1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub F.2 Cc.2⟩
  have hadd : Z.Z.ζ F = Z.Z.ζ D + Z.Z.ζ Cc := Z.Z.add D Cc F (by simp [D])
  have hD : Z.κ x - Z.E.i x = Z.Z.ζ D := by rw [hκ, hadd, hC]; ring
  rw [hD, Z.Z.iso D]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ fun I => ?_
  show ‖MvPowerSeries.coeff I (F.1 - Cc.1)‖ ≤ ρ
  rw [map_sub, hcoeff]
  by_cases hI : I = 0
  · subst hI
    have h0 : (PowerSeries.coeff 0 (W.ψ x) : Y.T.K') = x := W.const x
    have : MvPowerSeries.coeff (0 : Unit →₀ ℕ) Cc.1 = c := by simp [Cc, PowerSeries.C]
    rw [this]
    have : (⟨_, hmem ((0 : Unit →₀ ℕ) ())⟩ : Z.N₀) - c = 0 := by
      apply Subtype.ext; simp [c, h0]
    rw [this, norm_zero]; exact hρ
  · have hm : 0 < I () := by
      rcases Nat.eq_zero_or_pos (I ()) with h | h
      · exact absurd (Finsupp.ext fun u => by cases u; simpa using h) hI
      · exact h
    have : MvPowerSeries.coeff I Cc.1 = 0 := by simp [Cc, PowerSeries.C, MvPowerSeries.coeff_C, hI]
    rw [this, sub_zero]
    show ‖(-1 : Z.E.Q) ^ I () * Z.E.i _‖ ≤ ρ
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact hx _ hm

end

theorem leafAnchor_of_anchorStart_of_orthonormalFlat (hA : FlowMovesApproxHomBounded k p) (hO : FlatLevelOrthonormalOverUnitBall k p) : ExistsLeafAnchor k p := by
  classical
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ hW W Z
  obtain ⟨ρ₃, hρ₃, hbd⟩ := hA K P v G η n t s e' j hj hη hFr hsj Y hs he hkap F Δ
    (hO K P v G η n t s e' j hj hη hFr hsj Y hs he hkap) hW W
  set A := Y.T.an with hA_def
  let Pr : Fin A.e0 → Prop := fun i => (A.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj
  let σ0 : Fin (Fintype.card {i // ¬ Pr i}) ≃ {i // ¬ Pr i} := (Fintype.equivFin _).symm
  let σ1 : Fin (Fintype.card {i // Pr i}) ≃ {i // Pr i} := (Fintype.equivFin _).symm
  let s0' : Fin (Fintype.card {i // ¬ Pr i}) → A.kst := fun i => A.s0 (σ0 i).1
  let ss' : Fin (A.e'' + Fintype.card {i // Pr i}) → A.kst :=
    fun b => Sum.elim A.ss (fun i => A.s0 (σ1 i).1) (finSumFinEquiv.symm b)
  let τ : Fin (Fintype.card {i // ¬ Pr i}) ⊕ Fin (A.e'' + Fintype.card {i // Pr i}) ≃ Fin A.e0 ⊕ Fin A.e'' :=
    (Equiv.sumCongr σ0 (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) σ1))).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans ((Equiv.sumAssoc _ _ _).symm.trans
        (Equiv.sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumCompl Pr)) (Equiv.refl _))))
  have hτ : ∀ x, Sum.elim s0' ss' x = Sum.elim A.s0 A.ss (τ x) := by
    intro x
    rcases x with i | b
    · simp [τ, s0', Equiv.sumCompl]
    · rcases hb : finSumFinEquiv.symm b with b' | b'
      · simp [τ, ss', hb, Equiv.sumCompl]
      · simp [τ, ss', hb, Equiv.sumCompl]
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0' ss') := by
    have := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isPBasis_comp_equiv (p := p) τ A.pbst
    convert this using 1
    funext x; exact hτ x
  let al' : A.kst →+* Z.κ.fieldRange := Z.κ.rangeRestrictField.comp A.al
  set ρ' : ℝ := max A.ρ0 (max ρ₃ 0) with hρ'
  have hρ'lt : ρ' < 1 := max_lt A.ρ0_lt (max_lt hρ₃ one_pos)
  have hlnk : ∀ c : A.kst, ‖(Z.E.i.comp η).toRingHom c - ((al' c : Z.κ.fieldRange) : Z.E.Q)‖ ≤ ρ' := by
    intro c
    have h1 : ‖Z.E.i (η c) - Z.E.i ((A.al c : Y.T.K') : P)‖ ≤ A.ρ0 := by
      rw [← map_sub, Z.E.iso]; exact A.al_lnk c
    have h2 : ‖Z.κ (A.al c) - Z.E.i ((A.al c : Y.T.K') : P)‖ ≤ max ρ₃ 0 :=
      norm_startEmbedding_sub_le p Z (A.al c) (le_max_right _ _) fun m hm => (hbd c m hm).trans (le_max_left _ _)
    have : (Z.E.i.comp η).toRingHom c - ((al' c : Z.κ.fieldRange) : Z.E.Q) =
        (Z.E.i (η c) - Z.E.i ((A.al c : Y.T.K') : P)) - (Z.κ (A.al c) - Z.E.i ((A.al c : Y.T.K') : P)) := by
      simp [al']
    rw [this, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]; exact max_le_max h1 h2
  have hkt : ∀ c ∈ A.kap, c ≠ 0 → ‖(Z.E.i.comp η).toRingHom c‖ = 1 := fun c hc hc0 => by
    show ‖Z.E.i (η c)‖ = 1
    rw [Z.E.iso]; exact A.kap_triv c hc hc0
  have htr : ∀ c ∈ A.kst, c ≠ 0 → ‖(Z.E.i.comp η).toRingHom c‖ = 1 := fun c hc hc0 => by
    show ‖Z.E.i (η c)‖ = 1
    rw [Z.E.iso]; exact A.triv c hc hc0
  have hle' : ∀ c, ‖((al' c : Z.κ.fieldRange) : Z.E.Q)‖ ≤ 1 := fun c => by
    show ‖Z.κ (A.al c)‖ ≤ 1
    rw [Z.κ_iso]; exact A.al_le c
  have hnotj : ∀ i : Fin (Fintype.card {i // ¬ Pr i}), ∃ m : Fin n, (m : ℕ) < j ∧
      (A.s0 (σ0 i).1 : K) = t m := by
    intro i
    obtain ⟨i', hi'⟩ := Y.T.s0_mem (σ0 i).1
    have hnp : ¬ Pr (σ0 i).1 := (σ0 i).2
    rw [Y.tb_eq] at hi'
    refine ⟨Fin.castLE hj (Fin.cast Y.l_eq i'), ?_, hi'⟩
    rcases Nat.lt_or_ge ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) j with h | h
    · simpa using h
    · exfalso; apply hnp
      show (A.s0 (σ0 i).1 : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj
      have hlt' := (Fin.cast Y.l_eq i').isLt
      have hce : ((Fin.cast Y.l_eq i' : Fin (j + 1)) : ℕ) = (i' : ℕ) := Fin.coe_cast Y.l_eq i'
      rw [hi']; unfold Desingularization.LogResolution.ArtinSchreierFlows.lastCoord; congr 1; ext; simp; omega
  have has0 : ∀ i, ((al' (s0' i) : Z.κ.fieldRange) : Z.E.Q) = (Z.E.i.comp η).toRingHom (s0' i) := by
    intro i
    obtain ⟨m, hm, hmt⟩ := hnotj i
    have hB : (A.s0 (σ0 i).1 : K) ∈ Desingularization.LogResolution.DeckTransformations.baseSubfield k t j := by
      rw [hmt]; exact IntermediateField.subset_adjoin k _ ⟨m, hm, rfl⟩
    have hfix := W.apply_eq_C_of_base (A.al (A.s0 (σ0 i).1)) _ hB (A.al_s0 _)
    have hk := startEmbedding_eq_of_flow_eq_C p Z (A.al (A.s0 (σ0 i).1)) hfix
    show Z.κ (A.al (A.s0 (σ0 i).1)) = Z.E.i (η (A.s0 (σ0 i).1))
    rw [hk, A.al_s0]; rfl
  exact ⟨Desingularization.LogResolution.DeckTransformations.GroundFieldApproximation.mk A.kap A.e A.s A.pb A.fg hkt A.a A.kst _ _ s0' ss' hpb A.fin htr al' hle' has0 ρ' ρ'
    hρ'lt hρ'lt (fun b => hlnk _) hlnk A.kapq_le A.kst_le_kap, rfl, fun c hc hc' => rfl, hnotj⟩

theorem orthonormalFlat_of_orthonormality (hO : Desingularization.LogResolution.DeckTransformations.ForallOrthonormal k p) : FlatLevelOrthonormalOverUnitBall k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hs he hkap
  exact hO K P η n 0 (j + 1) (n - (j + 1)) Y.T

theorem leafAnchor_of_anchorStart_of_orthonormality (hA : FlowMovesApproxHomBounded k p) (hO : Desingularization.LogResolution.DeckTransformations.ForallOrthonormal k p) : ExistsLeafAnchor k p :=
  leafAnchor_of_anchorStart_of_orthonormalFlat k p hA (orthonormalFlat_of_orthonormality k p hO)

theorem movingCoord_mem_anchorBasis [CharP k p] : LastCoordMemExactBasis k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hsF heF hkap hsj' hlt
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  by_contra hB
  have he := Y.e''_eq
  rw [hsF, heF] at he hlt
  rw [max_eq_left (by omega : s ≤ j + 1)] at he
  obtain ⟨e0g, d0, r, hGe, hs, hsn, hGs, -⟩ := hF.lay
  let g : Fin G.e → Fin n := fun i =>
    ⟨if (i : ℕ) < e0g then i else s + ((i : ℕ) - e0g), by have := i.2; split_ifs <;> omega⟩
  have hg : ∀ i, (G.s i : K) = t (g i) := by
    intro i
    have hi := i.2
    rw [hGs i]
    by_cases h : (i : ℕ) < e0g
    · rw [if_pos h, seqOfFin, dif_pos (by omega)]
      congr 1
      ext
      simp [g, h]
    · rw [if_neg h, seqOfFin, dif_pos (by omega)]
      congr 1
      ext
      simp [g, h]
  have hcard := PositiveCoeffNormBound.card_eq_of_le_of_pow_mem (B := G.kap) (by rw [← hkap]; exact Y.T.an.kst_le_kap) Y.T.an.a
    (by rw [← hkap]; exact Y.T.an.kapq_le) Y.T.an.pbst G.pb
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
  have hm : ∀ i, ∃ m : Fin n, (m : ℕ) < j ∧ (Y.T.an.s0 i : K) = t m := by
    intro i
    obtain ⟨i0, hi'⟩ := Y.T.s0_mem i
    rw [Y.tb_eq i0] at hi'
    refine ⟨Fin.castLE hj (Fin.cast Y.l_eq i0), ?_, hi'⟩
    rw [Fin.val_castLE]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (Fin.cast Y.l_eq i0).2) with h | h
    · exact h
    · exfalso
      apply hB
      refine ⟨i, hi'.trans ?_⟩
      have : Fin.cast Y.l_eq i0 = Fin.last j := Fin.ext h
      rw [this]
      rfl
  choose f hf1 hf2 using hm
  have hfg : ∀ i, (f i : ℕ) < e0g ∨ (s ≤ (f i : ℕ) ∧ (f i : ℕ) < j) := by
    intro i
    have hmem : t (f i) ∈ G.kap := by
      rw [← hf2 i, ← hkap]
      exact Y.T.an.kst_le_kap (Y.T.an.s0 i).2
    obtain ⟨i'', hi''⟩ := PositiveCoeffNormBound.mem_range_of_apply_mem_of_isPBasis hF.sep G.pb g hg (f i) hmem
    have h1 := congrArg Fin.val hi''
    have h2 := hf1 i
    have h3 := i''.2
    simp only [g] at h1
    split_ifs at h1 <;> omega
  have hinj : Function.Injective (fun i => (f i : ℕ)) := by
    intro i i' h
    have h' : f i = f i' := Fin.ext h
    have := PositiveCoeffNormBound.injective_of_isPBasis Y.T.an.pbst (a₁ := Sum.inl i) (a₂ := Sum.inl i')
      (Subtype.ext ((hf2 i).trans ((congrArg t h').trans (hf2 i').symm)))
    exact Sum.inl_injective this
  have hle : Y.T.an.e0 ≤ e0g + (j - s) := by
    have h1 := Finset.card_le_card_of_injOn (fun i => (f i : ℕ)) (s := Finset.univ)
      (t := Finset.range e0g ∪ Finset.Ico s j) (by
        intro i _
        exact Finset.mem_union.2 ((hfg i).imp (fun h => Finset.mem_range.2 h) fun h => Finset.mem_Ico.2 h))
      hinj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le (Finset.range e0g) (Finset.Ico s j)
    rw [Finset.card_range, Nat.card_Ico] at h2
    omega
  omega

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
