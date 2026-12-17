import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitRadiusPointGeometry
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def InducedPresentationsKeepResiduePoint (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j)
    (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    InducesReducedPresentation ρ A.c.tor tor' → m ∈ A.c.M → InducesFamily A L Y ρ F' m m' →
    ∀ R' ∈ F'.X, ∀ q' ∈ m'.presentationsAt R', ∀ R i, LiesOverLevelPoint Y ρ R' R → L.restrictSubalgebra (m.A i) ≤ R → InducesReducedPresentation ρ (m.p i) q' →
    Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs tor'.τ (R' : Set K') ∧ Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (R' : Set K')

def UnitMinorAtIntegralPoint (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (ρo : L.baseChangePoint ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j)
    (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsResidueMapExtension L ξ ρ ρo → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    InducesReducedPresentation ρ A.c.tor tor' → m ∈ A.c.M → InducesFamily A L Y ρ F' m m' →
    ∀ R' ∈ F'.X, ∀ q' ∈ m'.presentationsAt R', ∀ R i, LiesOverLevelPoint Y ρ R' R → L.restrictSubalgebra (m.A i) ≤ R → InducesReducedPresentation ρ (m.p i) q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
    ∃ R₀ : Subalgebra g.vE.integer A.K, R₀ ≤ L.baseChangePoint ξ ∧ (∀ f : L.baseChangePoint ξ, (f : A.K) ∈ R₀ → ρo f ∈ R') ∧
      ∃ (c d : ℕ) (y : Fin c → L.baseChangePoint ξ) (W : Fin d → L.baseChangePoint ξ) (a : (Fin c ⊕ Fin d) → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).σ),
        Algebra.trdeg kk K' = ((c + d : ℕ) : Cardinal) ∧ (∀ j, ((y j : L.baseChangePoint ξ) : A.K) ∈ R₀) ∧ (∀ j, ((W j : L.baseChangePoint ξ) : A.K) ∈ R₀) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1)
          ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).τ (Sum.elim (fun j => ((y j : L.baseChangePoint ξ) : A.K)) (fun j => ((W j : L.baseChangePoint ξ) : A.K)) j))))

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem isLocalRing_of_mem_openSubspace {Y W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} (hY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y W) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ Y) :
    IsLocalRing R := by
  obtain ⟨A, -, hRA, -⟩ := hY.2 R hR
  obtain ⟨p, hp, rfl⟩ := hRA
  exact RestrictedLocalization.isLocalRing_localizationAt hp

theorem isUnitIn_of_residue_isUnitIn (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hloc : IsLocalRing R) (hRξ : R ≤ ξ) {R' : Subalgebra kk K'}
    (hdom : Desingularization.LogRegularModels.Dominates R' (imageSubalgebra ρ R)) (t : ξ) (htR : (t : L.FormField) ∈ R) (hu : Desingularization.LogRegularModels.IsUnitIn R' (ρ t)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (t : L.FormField) := by
  have hne : (t : L.FormField) ≠ 0 := fun h0 => by
    have : t = 0 := Subtype.ext h0
    exact hu.2.1 (by rw [this, map_zero])
  have hmem : ρ t ∈ imageSubalgebra ρ R := Algebra.subset_adjoin ⟨t, htR, rfl⟩
  have hU' : Desingularization.LogRegularModels.IsUnitIn (imageSubalgebra ρ R) (ρ t) := by
    by_contra hn
    exact (hdom.2 ⟨hmem, hn⟩).2 hu
  obtain ⟨w, hwR, hw⟩ := exists_eq_residue_of_mem_residueImage hρ hRξ hU'.2.2
  have h1 : ρ (t * w - 1) = 0 := by
    rw [RingHom.map_sub, map_mul, hw, mul_inv_cancel₀ hU'.2.1, map_one, sub_self]
  have hker := (hρ.ker _).1 h1
  have hxR : ((t * w : ξ) : L.FormField) ∈ R := by
    rw [Subalgebra.coe_mul]; exact R.mul_mem htR hwR
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨_, hxR⟩ : R) with hx | hx
  · obtain ⟨v, hv⟩ := hx.exists_right_inv
    have hv' : (t : L.FormField) * ((w : L.FormField) * (v : L.FormField)) = 1 := by
      have := congrArg Subtype.val hv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [← mul_assoc]; exact this
    refine ⟨htR, hne, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hv']
    exact R.mul_mem hwR v.2
  · exfalso
    obtain ⟨v, hv⟩ := hx.exists_right_inv
    have hv' : (1 - ((t * w : ξ) : L.FormField)) * (v : L.FormField) = 1 := by
      have := congrArg Subtype.val hv
      simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, AddSubgroupClass.coe_sub] using this
    have hm : ((t * w : ξ) : L.FormField) - 1 ∈ ξ := ξ.sub_mem (t * w).2 ξ.one_mem
    have hinv : (((t * w : ξ) : L.FormField) - 1) * (-(v : L.FormField)) = 1 := by linear_combination hv'
    refine hker.2 ⟨by rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]; exact hm, ?_, ?_⟩
    · rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one]; exact left_ne_zero_of_mul_eq_one hinv
    · rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, inv_eq_of_mul_eq_one_right hinv]
      exact ξ.neg_mem (hRξ v.2)
end

theorem one_mem_of_isUnitIn_inducedRadius {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField}
    {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j}
    (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ) (hπ : ∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R')
    {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X} (hm : m ∈ A.c.M) {R' : Subalgebra kk K'} (hR' : R' ∈ F'.X) {q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}
    {R : Subalgebra L.valuation.integer L.FormField} {i : m.ι} (hb : LiesOverLevelPoint Y ρ R' R) (hle : L.restrictSubalgebra (m.A i) ≤ R) (hi : InducesReducedPresentation ρ (m.p i) q')
    (hu : Desingularization.LogRegularModels.IsUnitIn R' q'.T) : (1 : K') ∈ F'.π R' := by
  obtain ⟨hRY, hRξ, hdom⟩ := hb
  obtain ⟨-, -, ⟨t, ht, hT⟩, -⟩ := hi
  have h1 : (1 : L.FormField) ∈ φ R := by
    by_contra hn
    have hTA : L.incl (t : L.FormField) ∈ m.A i := by rw [ht]; exact (m.chart i).2.2.1.1
    have htR : (t : L.FormField) ∈ R := hle hTA
    exact h.radius_not_isUnit_on_boundary R hRY hRξ hn m hm i hle (t : L.FormField) ht
      (isUnitIn_of_residue_isUnitIn hρ (isLocalRing_of_mem_openSubspace h.op hRY) hRξ hdom t htR (hT ▸ hu))
  rw [hπ R' hR']
  exact Submodule.subset_span ⟨R, ⟨hRY, hRξ, hdom⟩, 1, by simpa using h1, map_one ρ⟩

theorem unitRadiusPointGeometry_of_unitRows (hK : InducedPresentationsKeepResiduePoint g) (hR : UnitMinorAtIntegralPoint g) : UnitRadiusPointGeometry g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu
  obtain ⟨hkt, hkq⟩ := hK A L 𝔰 G Y ξ φ K' ρ F' tor' m m' h hρ hX hπ hti hm hr R' hR' q' hq' R i hb hle hi
  exact ⟨one_mem_of_isUnitIn_inducedRadius h hρ hπ hm hR' hb hle hi hu, hkt, hkq, hR A L 𝔰 G Y ξ φ K' ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu⟩

theorem unitRadiusLogSubmersive_of_unitRows [Desingularization.PerfectBaseField kk] (hK : InducedPresentationsKeepResiduePoint g) (hR : UnitMinorAtIntegralPoint g) (hO : ExistsResidueMapAndCenter g) : UnitRadiusLogSubmersive g :=
  unitRadiusLogSubmersive_of_pointGeometry (unitRadiusPointGeometry_of_unitRows hK hR) hO

end Desingularization.SemistableReduction.LevelIdeals
