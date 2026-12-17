import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CompExpandCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyCodim
import Desingularization.SemistableReduction.SeriesFamilies.CubeDominatedPoints
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R' S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' S).add_mem ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := rfl
    rw [e]
    exact (Submodule.span R' S).smul_mem _ hy

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {z R : Subalgebra k K} (hw : w.HasCenter z) (hd : Desingularization.LogRegularModels.Dominates z R) :
    w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hf, hU.2.1, hd.1 hU.2.2⟩
  · intro hU
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hU⟩).2

theorem isPoint_of_mem (hV : BirationalAlgebra.NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {z : Subalgebra k K} (hz : z ∈ W) :
    BirationalAlgebra.IsPoint z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact ⟨A, hA, hzA⟩

theorem exists_finite_generators_of_isIdealSheaf (hI : BirationalAlgebra.CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = Desingularization.LogRegularModels.spanIn R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨hsub, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt (BallCodimension.isOpenIn_self hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => hJT ▸ (Submodule.subset_span hx : x ∈ Desingularization.LogRegularModels.spanIn R T)
  exact ⟨hsub, T, hT, ⟨f, hfT⟩, hTJ.trans hsub, hJT, f, hTJ hfT, hf0⟩

theorem one_mem_apply_top_of_top_mem (hI : BirationalAlgebra.CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J)
    (htop : (⊤ : Subalgebra k K) ∈ W) : (1 : K) ∈ J ⊤ := by
  obtain ⟨-, T, -, -, -, hJT, f, hf, hf0⟩ := exists_finite_generators_of_isIdealSheaf hI hW hJ htop
  have hm : f⁻¹ * f ∈ J ⊤ := by
    rw [hJT] at hf ⊢
    have := (Submodule.span (⊤ : Subalgebra k K) T).smul_mem (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) hf
    exact this
  rwa [inv_mul_cancel₀ hf0] at hm

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem exists_dominates_span_eq_of_pull_eq_span (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k)
    (hset : Cubes.IsBallLocalization A B i T N s V C c J') {E : Desingularization.LogRegularModels.IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {g : B.K} (hg : Desingularization.LogRegularModels.pullback B.space E z = Desingularization.LogRegularModels.spanIn z {g}) :
    ∃ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₀ ∧ BirationalAlgebra.IsLocalSubalgebra z ∧ g ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z ∧ Desingularization.LogRegularModels.spanIn z (E R₀) = Desingularization.LogRegularModels.spanIn z {g} ∧
      E R₀ ⊆ R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  have hloc : BirationalAlgebra.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hpE : Desingularization.LogRegularModels.pullback B.F.X E z = Desingularization.LogRegularModels.spanIn z (E R₀) := hI.pull_at B.F.var hR₀ hloc hdom
  obtain ⟨hER, -, -, -, -, -, f, hf, hf0⟩ := exists_finite_generators_of_isIdealSheaf hI B.F.var hE.1 hR₀
  have hgg : g ∈ Desingularization.LogRegularModels.spanIn z {g} := Submodule.subset_span rfl
  have hgz : g ∈ z := by
    rw [← hg, hpE] at hgg
    exact CubeCodimension.spanIn_subset_of_le z z le_rfl _ (hER.trans hdom.1) hgg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf' : f ∈ Desingularization.LogRegularModels.spanIn z (E R₀) := Submodule.subset_span hf
    rw [← hpE, hg] at hf'
    obtain ⟨a, -, ha⟩ := (CubeCodimension.mem_spanIn_singleton_iff z 0 f).1 hf'
    exact hf0 (by rw [ha, mul_zero])
  refine ⟨R₀, hR₀, hdom, hloc, ⟨hgz, hg0, ?_⟩, by rw [← hpE, hg], hER⟩
  rw [hI.pull_self C.var C.idl hz, hset.loc.π_eq z hz, hI.pull_at B.F.var hR₀ hloc hdom]
  apply CubeCodimension.spanIn_subset_rad_of_le z z le_rfl hgz
  intro b hb'
  obtain ⟨hbR, n, hn⟩ := hE.2.2 R₀ hR₀ (CubeCodimension.mem_pull_of_mem B.F.X B.F.π hR₀ hb')
  refine ⟨hdom.1 hbR, n, ?_⟩
  rw [← hg, hpE]
  exact spanIn_mono hdom.1 _ hn

theorem exists_mem_eq_mul_of_valuation_le_idealNorm (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hvt : BirationalAlgebra.ValuativeCriterion k) (hicl : BirationalAlgebra.IntegralClosureProperties k)
    (hpt : BirationalAlgebra.SeminormPointProperties k) (hset : Cubes.IsBallLocalization A B i T N s V C c J') {E : Desingularization.LogRegularModels.IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : Desingularization.LogRegularModels.pullback B.space E z = Desingularization.LogRegularModels.spanIn z {g}) {f' : B.K}
    (hf' : ∀ u' ∈ B.F.tube {z}, u'.v f' ≤ B.idealNorm E u') : ∃ h ∈ z, f' = h * g := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominates_span_eq_of_pull_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := exists_finite_generators_of_isIdealSheaf hI B.F.var hE.1 hR₀
  have hzpt := isPoint_of_mem hV C.var hz
  have key : ∀ w : Desingularization.LogRegularModels.SeminormPoint k B.K, w.R = ⊤ → w.HasCenter z → w.v f' ≤ w.v g := by
    intro w hw hwc
    have hwt : w ∈ B.F.tube {z} := by
      refine ⟨?_, ?_, z, rfl, hwc⟩
      · rw [hw]; exact hV.top B.F.var
      · rw [hw]; exact one_mem_apply_top_of_top_mem hI B.F.var B.F.idl (hV.top B.F.var)
    refine (hf' w hwt).trans ?_
    obtain ⟨⟨g₁, hg₁T, hnm⟩, -⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hwc hdom) hTf hTn hTR hET
    show Desingularization.LogRegularModels.idealNorm B.F.X E w ≤ w.v g
    rw [hnm]
    have hg₁E : g₁ ∈ E R₀ := by rw [hET]; exact Submodule.subset_span hg₁T
    have hg₁ : g₁ ∈ Desingularization.LogRegularModels.spanIn z {g} := hspan ▸ (Submodule.subset_span hg₁E : g₁ ∈ Desingularization.LogRegularModels.spanIn z (E R₀))
    obtain ⟨a, ha, rfl⟩ := (CubeCodimension.mem_spanIn_singleton_iff z g g₁).1 hg₁
    rw [w.mul a (hwc.1 ha) g (hwc.1 hmono.1)]
    exact mul_le_of_le_one_left (w.nonneg g) (hwc.2 a ha).1
  have hf'i : f' ∈ Desingularization.LogRegularModels.integralClosureIdeal z {g} :=
    (hvt.test hzpt (Set.finite_singleton g) ⟨g, rfl, hmono.2.1⟩).2 (fun w hw hwc => ⟨g, rfl, key w hw hwc⟩)
  rw [hicl.princ (hb.pt hzpt).2.1] at hf'i
  obtain ⟨a, ha, e⟩ := (CubeCodimension.mem_spanIn_singleton_iff z g f').1 hf'i
  exact ⟨a, ha, e⟩

theorem valuation_le_idealNorm_and_idealNorm_pos (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hicl : BirationalAlgebra.IntegralClosureProperties k) (hpt : BirationalAlgebra.SeminormPointProperties k)
    (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hlf : Cubes.LocalizationProperties k) (hset : Cubes.IsBallLocalization A B i T N s V C c J') {E : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : Desingularization.LogRegularModels.pullback B.space E z = Desingularization.LogRegularModels.spanIn z {g})
    {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ C.tube C.X) (hcz : u.HasCenter z) : u.v g ≤ B.idealNorm E u ∧ 0 < B.idealNorm E u := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominates_span_eq_of_pull_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := exists_finite_generators_of_isIdealSheaf hI B.F.var hE.1 hR₀
  obtain ⟨⟨g₁, -, hnm⟩, hle⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hcz hdom) hTf hTn hTR hET
  have hnn : 0 ≤ B.idealNorm E u := by
    show 0 ≤ Desingularization.LogRegularModels.idealNorm B.F.X E u
    rw [hnm]
    exact u.nonneg g₁
  refine ⟨hicl.norm hcz (fun x hx => hcz.1 (hdom.1 (hER hx))) (hcz.1 hmono.1) ?_ hnn hle, ?_⟩
  · exact hicl.span.2.2.1 (hspan ▸ (Submodule.subset_span rfl : g ∈ Desingularization.LogRegularModels.spanIn z {g}))
  · exact hM.pos (hM.self B.F).1 (BallCodimension.isOpenIn_self B.F.var) hE.1 hE.2.2 ((hlf B J' C c hset.loc).2.1 hu)

end
end Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
