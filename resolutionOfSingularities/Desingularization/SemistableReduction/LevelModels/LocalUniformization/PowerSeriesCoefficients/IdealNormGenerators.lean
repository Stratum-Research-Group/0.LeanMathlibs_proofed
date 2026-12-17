import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansionCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) : span R S ⊆ span R' S := by
  intro x hx
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R' S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' S).add_mem ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := rfl
    rw [e]; exact (Submodule.span R' S).smul_mem _ hy

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {z R : Subalgebra vk.integer K} (hw : w.HasCenter z) (hd : Dominates z R) :
    w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hf, hU.2.1, hd.1 hU.2.2⟩
  · intro hU
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hU⟩).2

theorem isPoint_of_mem (hV : CommutativeAlgebra.VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {z : Subalgebra vk.integer K} (hz : z ∈ W) :
    CommutativeAlgebra.IsPoint z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact ⟨A, hA, hzA⟩

theorem exists_finite_generators_of_isCoherentIdealSheaf (hI : CommutativeAlgebra.IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J)
    {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = span R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨hsub, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt (AgreementModNonunits.isOpenSubspace_self hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => hJT ▸ (Submodule.subset_span hx : x ∈ span R T)
  exact ⟨hsub, T, hT, ⟨f, hfT⟩, hTJ.trans hsub, hJT, f, hTJ hfT, hf0⟩

theorem one_mem_apply_top (hI : CommutativeAlgebra.IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J)
    (htop : (⊤ : Subalgebra vk.integer K) ∈ W) : (1 : K) ∈ J ⊤ := by
  obtain ⟨-, T, -, -, -, hJT, f, hf, hf0⟩ := exists_finite_generators_of_isCoherentIdealSheaf hI hW hJ htop
  have hm : f⁻¹ * f ∈ J ⊤ := by
    rw [hJT] at hf ⊢
    have := (Submodule.span (⊤ : Subalgebra vk.integer K) T).smul_mem (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra vk.integer K)) hf
    exact this
  rwa [inv_mul_cancel₀ hf0] at hm

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : CubeTowers.LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem exists_dominates_generator_mem_monomials (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk)
    (hset : CubeTowers.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf vk B.K} (hE : B.F.IsAdmissibleIdeal B.variety E) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ C.X) {g : B.K} (hg : pullback B.variety E z = span z {g}) :
    ∃ R₀ ∈ B.variety, Dominates z R₀ ∧ CommutativeAlgebra.IsLocalSubalgebra z ∧ g ∈ monomials (pullback C.X C.π) z ∧ span z (E R₀) = span z {g} ∧
      E R₀ ⊆ R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  have hloc : CommutativeAlgebra.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hpE : pullback B.F.X E z = span z (E R₀) := hI.pull_at B.F.var hR₀ hloc hdom
  obtain ⟨hER, -, -, -, -, -, f, hf, hf0⟩ := exists_finite_generators_of_isCoherentIdealSheaf hI B.F.var hE.1 hR₀
  have hgg : g ∈ span z {g} := Submodule.subset_span rfl
  have hgz : g ∈ z := by
    rw [← hg, hpE] at hgg
    exact CubeMonomials.span_subset_of_subset z z le_rfl _ (hER.trans hdom.1) hgg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf' : f ∈ span z (E R₀) := Submodule.subset_span hf
    rw [← hpE, hg] at hf'
    obtain ⟨a, -, ha⟩ := (CubeMonomials.mem_span_singleton_iff z 0 f).1 hf'
    exact hf0 (by rw [ha, mul_zero])
  refine ⟨R₀, hR₀, hdom, hloc, ⟨hgz, hg0, ?_⟩, by rw [← hpE, hg], hER⟩
  rw [hI.pull_self C.var C.idl hz, hset.loc.π_eq z hz, hI.pull_at B.F.var hR₀ hloc hdom]
  apply CubeMonomials.span_subset_radical_singleton z z le_rfl hgz
  intro b hb'
  obtain ⟨hbR, n, hn⟩ := hE.2.2 R₀ hR₀ (CubeMonomials.mem_pullback_of_mem B.F.X B.F.π hR₀ hb')
  refine ⟨hdom.1 hbR, n, ?_⟩
  rw [← hg, hpE]
  exact span_mono hdom.1 _ hn

theorem exists_mul_generator_of_le_idealNorm (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hvt : CommutativeAlgebra.ValuativeTest vk) (hicl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk)
    (hpt : CommutativeAlgebra.ValuationPointProperties vk) (hset : CubeTowers.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf vk B.K} (hE : B.F.IsAdmissibleIdeal B.variety E)
    {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.variety E z = span z {g}) {f' : B.K}
    (hf' : ∀ u' ∈ B.F.tube {z}, u'.v f' ≤ B.idealNorm E u') : ∃ h ∈ z, f' = h * g := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominates_generator_mem_monomials hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := exists_finite_generators_of_isCoherentIdealSheaf hI B.F.var hE.1 hR₀
  have hzpt := isPoint_of_mem hV C.var hz
  have key : ∀ w : SeminormPoint vk B.K, w.R = ⊤ → w.HasCenter z → w.v f' ≤ w.v g := by
    intro w hw hwc
    have hwt : w ∈ B.F.tube {z} := by
      refine ⟨?_, ?_, z, rfl, hwc⟩
      · rw [hw]; exact hV.top B.F.var
      · rw [hw]; exact one_mem_apply_top hI B.F.var B.F.idl (hV.top B.F.var)
    refine (hf' w hwt).trans ?_
    obtain ⟨⟨g₁, hg₁T, hnm⟩, -⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hwc hdom) hTf hTn hTR hET
    show idealNorm B.F.X E w ≤ w.v g
    rw [hnm]
    have hg₁E : g₁ ∈ E R₀ := by rw [hET]; exact Submodule.subset_span hg₁T
    have hg₁ : g₁ ∈ span z {g} := hspan ▸ (Submodule.subset_span hg₁E : g₁ ∈ span z (E R₀))
    obtain ⟨a, ha, rfl⟩ := (CubeMonomials.mem_span_singleton_iff z g g₁).1 hg₁
    rw [w.mul a (hwc.1 ha) g (hwc.1 hmono.1)]
    exact mul_le_of_le_one_left (w.nonneg g) (hwc.2 a ha).1
  have hf'i : f' ∈ integralClosureIdeal z {g} :=
    (hvt.test hzpt (Set.finite_singleton g) ⟨g, rfl, hmono.2.1⟩).2 (fun w hw hwc => ⟨g, rfl, key w hw hwc⟩)
  rw [hicl.princ (hb.pt hzpt).2.1] at hf'i
  obtain ⟨a, ha, e⟩ := (CubeMonomials.mem_span_singleton_iff z g f').1 hf'i
  exact ⟨a, ha, e⟩

theorem toFun_generator_le_idealNorm (hb : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hicl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hpt : CommutativeAlgebra.ValuationPointProperties vk)
    (hM : CommutativeAlgebra.ModelProperties vk) (hlf : CubeTowers.LocalizationProperties vk) (hset : CubeTowers.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf vk B.K}
    (hE : B.F.IsAdmissibleIdeal B.variety E) {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.variety E z = span z {g})
    {u : SeminormPoint vk B.K} (hu : u ∈ C.tube C.X) (hcz : u.HasCenter z) : u.v g ≤ B.idealNorm E u ∧ 0 < B.idealNorm E u := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominates_generator_mem_monomials hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := exists_finite_generators_of_isCoherentIdealSheaf hI B.F.var hE.1 hR₀
  obtain ⟨⟨g₁, -, hnm⟩, hle⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hcz hdom) hTf hTn hTR hET
  have hnn : 0 ≤ B.idealNorm E u := by show 0 ≤ idealNorm B.F.X E u; rw [hnm]; exact u.nonneg g₁
  refine ⟨hicl.norm hcz (fun x hx => hcz.1 (hdom.1 (hER hx))) (hcz.1 hmono.1) ?_ hnn hle, ?_⟩
  · exact hicl.span.2.2.1 (hspan ▸ (Submodule.subset_span rfl : g ∈ span z {g}))
  · exact hM.pos (hM.self B.F).1 (AgreementModNonunits.isOpenSubspace_self B.F.var) hE.1 hE.2.2 ((hlf B J' C c hset.loc).2.1 hu)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallPresentationGenerators
