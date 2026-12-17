import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumInrFinsupp
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeMonomialPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span R' S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' S).add_mem ha hb
  | smul a y _ hy =>
    have e : a • y = (⟨(a : K), h a.2⟩ : R') • y := rfl
    rw [e]
    exact (Submodule.span R' S).smul_mem _ hy

theorem hasCenter_of_dominates {w : SeminormPoint k K} {z R : Subalgebra k K} (hw : w.HasCenterOn z) (hd : Dominates z R) :
    w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hf, hU.2.1, hd.1 hU.2.2⟩
  · intro hU
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hU⟩).2

theorem isPoint_of_mem (hV : BirationalSubalgebras.VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {z : Subalgebra k K} (hz : z ∈ W) :
    BirationalSubalgebras.IsPoint z := by
  obtain ⟨A, hA, hzA, -⟩ := hV.pt hW hz
  exact ⟨A, hA, hzA⟩

theorem subset_and_exists_finite_generators (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨hsub, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hI.at_pt (CongruenceModNonUnits.isOpenIn_self hW) hJ hR
  have hTJ : T ⊆ J R := fun x hx => hJT ▸ (Submodule.subset_span hx : x ∈ spanIn R T)
  exact ⟨hsub, T, hT, ⟨f, hfT⟩, hTJ.trans hsub, hJT, f, hTJ hfT, hf0⟩

theorem one_mem_apply_top (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    (htop : (⊤ : Subalgebra k K) ∈ W) : (1 : K) ∈ J ⊤ := by
  obtain ⟨-, T, -, -, -, hJT, f, hf, hf0⟩ := subset_and_exists_finite_generators hI hW hJ htop
  have hm : f⁻¹ * f ∈ J ⊤ := by
    rw [hJT] at hf ⊢
    have := (Submodule.span (⊤ : Subalgebra k K) T).smul_mem (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k K)) hf
    exact this
  rwa [inv_mul_cancel₀ hf0] at hm

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : BallAppending.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_dominated_mem_monomials_of_pullback_eq_span (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g}) :
    ∃ R₀ ∈ B.space, Dominates z R₀ ∧ BirationalSubalgebras.IsLocalSubalgebra z ∧ g ∈ monomials (pullback C.X C.π) z ∧ spanIn z (E R₀) = spanIn z {g} ∧
      E R₀ ⊆ R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hpE : pullback B.F.X E z = spanIn z (E R₀) := hI.pull_at B.F.var hR₀ hloc hdom
  obtain ⟨hER, -, -, -, -, -, f, hf, hf0⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  have hgg : g ∈ spanIn z {g} := Submodule.subset_span rfl
  have hgz : g ∈ z := by
    rw [← hg, hpE] at hgg
    exact CubePullbackMonomials.spanIn_subset_of_le z z le_rfl _ (hER.trans hdom.1) hgg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf' : f ∈ spanIn z (E R₀) := Submodule.subset_span hf
    rw [← hpE, hg] at hf'
    obtain ⟨a, -, ha⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z 0 f).1 hf'
    exact hf0 (by rw [ha, mul_zero])
  refine ⟨R₀, hR₀, hdom, hloc, ⟨hgz, hg0, ?_⟩, by rw [← hpE, hg], hER⟩
  rw [hI.pull_self C.var C.idl hz, hset.loc.π_eq z hz, hI.pull_at B.F.var hR₀ hloc hdom]
  apply CubePullbackMonomials.spanIn_subset_radicalIn_singleton_of_le z z le_rfl hgz
  intro b hb'
  obtain ⟨hbR, n, hn⟩ := hE.2.2 R₀ hR₀ (CubePullbackMonomials.mem_pullback_of_mem B.F.X B.F.π hR₀ hb')
  refine ⟨hdom.1 hbR, n, ?_⟩
  rw [← hg, hpE]
  exact spanIn_mono hdom.1 _ hn

theorem exists_mem_eq_mul_of_forall_tube_le_idealNorm (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hvt : BirationalSubalgebras.ValuativeCriterion k) (hicl : BirationalSubalgebras.IntegralClosureProperties k)
    (hpt : BirationalSubalgebras.ValuativePointProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K} (hE : B.F.IsAdmissibleIdeal B.space E)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g}) {f' : B.K}
    (hf' : ∀ u' ∈ B.F.tube {z}, u'.v f' ≤ B.idealNorm E u') : ∃ h ∈ z, f' = h * g := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  have hzpt := isPoint_of_mem hV C.var hz
  have key : ∀ w : SeminormPoint k B.K, w.R = ⊤ → w.HasCenterOn z → w.v f' ≤ w.v g := by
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
    have hg₁ : g₁ ∈ spanIn z {g} := hspan ▸ (Submodule.subset_span hg₁E : g₁ ∈ spanIn z (E R₀))
    obtain ⟨a, ha, rfl⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z g g₁).1 hg₁
    rw [w.mul a (hwc.1 ha) g (hwc.1 hmono.1)]
    exact mul_le_of_le_one_left (w.nonneg g) (hwc.2 a ha).1
  have hf'i : f' ∈ integralClosureIdeal z {g} :=
    (hvt.test hzpt (Set.finite_singleton g) ⟨g, rfl, hmono.2.1⟩).2 (fun w hw hwc => ⟨g, rfl, key w hw hwc⟩)
  rw [hicl.princ (hb.pt hzpt).2.1] at hf'i
  obtain ⟨a, ha, e⟩ := (CubePullbackMonomials.mem_spanIn_singleton_iff z g f').1 hf'i
  exact ⟨a, ha, e⟩

theorem toFun_le_idealNorm_and_pos (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hicl : BirationalSubalgebras.IntegralClosureProperties k) (hpt : BirationalSubalgebras.ValuativePointProperties k)
    (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k) (hset : BallAppending.IsBallLocalization A B i T N s V C c J') {E : IdealSheaf k B.K}
    (hE : B.F.IsAdmissibleIdeal B.space E) {z : Subalgebra k B.K} (hz : z ∈ C.X) {g : B.K} (hg : pullback B.space E z = spanIn z {g})
    {u : SeminormPoint k B.K} (hu : u ∈ C.tube C.X) (hcz : u.HasCenterOn z) : u.v g ≤ B.idealNorm E u ∧ 0 < B.idealNorm E u := by
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  obtain ⟨-, T₀, hTf, hTn, hTR, hET, -⟩ := subset_and_exists_finite_generators hI B.F.var hE.1 hR₀
  obtain ⟨⟨g₁, -, hnm⟩, hle⟩ := hpt.norm B.F.var hR₀ (hasCenter_of_dominates hcz hdom) hTf hTn hTR hET
  have hnn : 0 ≤ B.idealNorm E u := by
    show 0 ≤ idealNorm B.F.X E u
    rw [hnm]
    exact u.nonneg g₁
  refine ⟨hicl.norm hcz (fun x hx => hcz.1 (hdom.1 (hER hx))) (hcz.1 hmono.1) ?_ hnn hle, ?_⟩
  · exact hicl.span.2.2.1 (hspan ▸ (Submodule.subset_span rfl : g ∈ spanIn z {g}))
  · exact hM.pos (hM.self B.F).1 (CongruenceModNonUnits.isOpenIn_self B.F.var) hE.1 hE.2.2 ((hlf B J' C c hset.loc).2.1 hu)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients
