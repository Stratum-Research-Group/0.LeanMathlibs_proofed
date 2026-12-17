import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MulInvIdealCoefficients
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.HIdealPrincipalityConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ReducedPresentation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.DeltaIdealStable

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
  {ρ : ξ →+* K'} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}

theorem div_mem_span_image_div {R : Subalgebra L.valuation.integer L.FormField} {S : Set L.FormField} (x : L.FormField) {h : L.FormField} (hh : h ∈ Submodule.span R S) :
    h / x ∈ Submodule.span R ((fun s => s / x) '' S) := by
  induction hh using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
  | zero => rw [zero_div]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_div]; exact Submodule.add_mem _ ha hb
  | smul a y _ hy =>
    have : (a • y) / x = a • (y / x) := by
      show ((a : L.FormField) * y) / x = (a : L.FormField) * (y / x)
      ring
    rw [this]; exact Submodule.smul_mem _ _ hy

theorem exists_residue_mem_span_image {R : Subalgebra L.valuation.integer L.FormField} {R' : Subalgebra kk K'} (hRξ : R ≤ ξ) (hRR' : imageSubalgebra ρ R ≤ R') {S : Set L.FormField} (hS : S ⊆ ξ)
    {y : L.FormField} (hy : y ∈ Submodule.span R S) : ∃ hy' : y ∈ ξ, ρ ⟨y, hy'⟩ ∈ Submodule.span R' (imageSet ρ S) := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact ⟨hS hy, Submodule.subset_span ⟨⟨y, hS hy⟩, hy, rfl⟩⟩
  | zero => exact ⟨ξ.zero_mem, by
      have : (⟨0, ξ.zero_mem⟩ : ξ) = 0 := rfl
      rw [this, map_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨ξ.add_mem ha1 hb1, ?_⟩
    have : (⟨a + b, ξ.add_mem ha1 hb1⟩ : ξ) = ⟨a, ha1⟩ + ⟨b, hb1⟩ := rfl
    rw [this, RingHom.map_add]
    exact Submodule.add_mem _ ha2 hb2
  | smul a y _ hy =>
    obtain ⟨hy1, hy2⟩ := hy
    have ha : (a : L.FormField) ∈ ξ := hRξ a.2
    refine ⟨ξ.mul_mem ha hy1, ?_⟩
    have : (⟨a • y, ξ.mul_mem ha hy1⟩ : ξ) = ⟨(a : L.FormField), ha⟩ * ⟨y, hy1⟩ := rfl
    rw [this, map_mul]
    exact Submodule.smul_mem _ (⟨_, hRR' (VerticalResolutionHypotheses.mem_imageSubalgebra (ρ := ρ) ⟨(a : L.FormField), ha⟩ a.2)⟩ : R') hy2

theorem deltaSet_eq_residueImage_div {R' : Subalgebra kk K'} {R : Subalgebra L.valuation.integer L.FormField} (huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R) (hb : LiesOverLevelPoint Y ρ R' R) (x : L.FormField) :
    deltaGenerators Y ρ x R' = imageSet ρ ((fun h => h / x) '' monomialMultipleIdeal L ξ x R) := by
  ext z
  constructor
  · rintro ⟨R₂, hb₂, h, hh, hm, rfl⟩
    rw [huq R₂ hb₂] at hh
    exact ⟨⟨h / x, hm⟩, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨f, ⟨h, hh, hf⟩, rfl⟩
    refine ⟨R, hb, h, hh, by rw [show h / x = ↑f from hf]; exact f.2, ?_⟩
    congr 1
    exact Subtype.ext hf
end

theorem preservesCoeffs_deltaInvProdIdeal_of_inducesReducedPresentation (hLevelModelStrictStability : LevelModelStrictStability g) (hH : MonomialIdealsCoherentStable g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hV : VerticalSetting A L 𝔰 G Y ξ φ) {x : L.FormField} (hx : x ∈ monomialsAtPoint L ξ)
    {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {R' : Subalgebra kk K'} {R : Subalgebra L.valuation.integer L.FormField}
    (huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R) (hb : LiesOverLevelPoint Y ρ R' R) {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE A.K} (hp : IsPresentationAt A L R p) {q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}
    (hind : InducesReducedPresentation ρ p q') (hkR' : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (R' : Set K')) : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q'.τ (deltaInvProdIdeal Y ρ x R') := by
  have hx' := hx
  obtain ⟨hxξ, hx0, -⟩ := hx'
  have hpξ : IsPresentationAt A L ξ p := by
    rcases hp with rfl | ⟨m, hm, i, rfl, hi⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm, i, rfl, hi.trans hb.2.1⟩
  have hmono : ∀ S ∈ ({ξ} : Set (Subalgebra L.valuation.integer L.FormField)), IsMonomialAt L (fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x}) S := by
    intro S hS
    rw [Set.mem_singleton_iff] at hS
    subst hS
    show (Submodule.span S {x} : Set L.FormField) = Submodule.span S ((Submodule.span S {x} : Set L.FormField) ∩ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials L.uniformizerIdeal S)
    congr 1
    exact le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨Submodule.subset_span rfl, hx⟩)))
      (Submodule.span_le.2 fun y hy => hy.1)
  have hsc := (hLevelModelStrictStability A L 𝔰 hV.ok hV.mod).2.1 {ξ} _ (Set.singleton_subset_iff.2 (hV.op.1 hV.memY)) hmono ξ rfl p hpξ
  have hsc' := hsc x (Submodule.subset_span rfl)
  choose c hc hce using hsc'
  choose a ha using fun d => Submodule.mem_span_singleton.1 (hc d)
  have hax : ∀ d, L.incl ((a d : L.FormField) * x) = coeff d (p.τ (L.incl x)) := fun d => by
    rw [← hce d, ← ha d]; rfl
  rcases q' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  dsimp only at hN
  subst hN
  rw [induces_iff_induces_comp_inclusion, InducedSeries.isInducedPresentation_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  have hι : Function.Injective (subalgebraToField L ξ) := subalgebraToField_injective L ξ
  let Gx' : MvPowerSeries (Fin p.N) ξ := a
  obtain ⟨Gx, hGx1, -⟩ := hI ⟨x, hxξ⟩
  have hGxe : Gx = C ⟨x, hxξ⟩ * Gx' := by
    apply InducedSeries.map_injective hι
    ext d
    rw [hGx1, coeff_map, coeff_C_mul]
    show coeff d (p.τ (L.incl x)) = L.incl (x * (a d : L.FormField))
    rw [← hax d, mul_comm]
  have ha0 : a 0 = 1 := by
    have e0 := hax 0
    rw [coeff_zero_eq_constantCoeff_apply, p.id0] at e0
    have : (a 0 : L.FormField) * x = 1 * x := by rw [one_mul]; exact L.incl.injective e0
    exact Subtype.ext (mul_right_cancel₀ hx0 this)
  have hu0 : constantCoeff (map ρ Gx') = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]
    show ρ (a 0) = 1
    rw [ha0, map_one]
  have hk : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ' (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (deltaGenerators Y ρ x R')) := by
    rw [deltaSet_eq_residueImage_div huq hb x]
    refine hasCoeffsIn_mulInvIdeal_of_coeff_mul_mem τ' i0' hkR' (map ρ Gx') hu0 fun δ hδ d => ?_
    obtain ⟨w, ⟨h, hh, hhw⟩, rfl⟩ := hδ
    obtain ⟨Gw, hGw1, hGw2⟩ := hI w
    rw [← hGw2, ← map_mul, coeff_map]
    set e : ξ := coeff d (Gw * Gx') with he
    refine ⟨e, ⟨x * (e : L.FormField), ?_, ?_⟩, rfl⟩
    · obtain ⟨c₁, hc₁, hce₁⟩ := (hH A L 𝔰 G Y ξ φ hV x hx).2.2.1 R hb.1 p hp h hh d
      have hhx : h = x * (w : L.FormField) := by rw [← hhw]; field_simp
      have e2 : L.incl c₁ = L.incl (x * (e : L.FormField)) := by
        rw [hce₁, hhx, map_mul, map_mul]
        change coeff d (p.τ (subalgebraToField L ξ ⟨x, hxξ⟩) * p.τ (subalgebraToField L ξ w)) = _
        rw [← hGx1, ← hGw1, hGxe, ← map_mul, coeff_map]
        show L.incl ((coeff d (C ⟨x, hxξ⟩ * Gx' * Gw) : ξ) : L.FormField) = _
        rw [mul_assoc, coeff_C_mul, mul_comm Gx' Gw]
        rfl
      rw [← L.incl.injective e2]
      exact hc₁
    · show x * (e : L.FormField) / x = _
      field_simp
  exact hk

end Desingularization.SemistableReduction.LevelIdeals.DeltaIdealStable
