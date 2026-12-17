import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallCoordinateCodim
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.CodimLEAtNonunitCenter (k : Type u) [Field k] : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J' (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) (E : Desingularization.LogRegularModels.IdealSheaf k B.K) (m : ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c c' → A.CodimLE (m + 1) → B.F.IsAdmissibleIdeal B.space E →
  (∀ z ∈ C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space E) z) →
  ∀ u ∈ C.tube C.X, ∀ z ∈ C.X, u.HasCenter z → ¬ Desingularization.LogRegularModels.IsUnitIn z T → u.v T < 1 →
  (∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) ∧ ∃ f ∈ y,
    (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') ∧ ∃ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
      u.v (coeff d (p.τ (i f))) = B.idealNorm E u) →
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c' z m

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_tube_of_hasCenter (hlf : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X}
    (hloc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization B.F C B.c c J') {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ C.tube C.X) {z : Subalgebra k B.K} (hcz : u.HasCenter z) :
    u ∈ B.F.tube {z} := by
  have h := (hlf B J' C c hloc).1
  rw [h] at hu
  exact ⟨hu.1, hu.2.1, z, rfl, hcz⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_of_isBallLocalization (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
    {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hset : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hset.loc.op.1 hz
  rw [hset.cube.X_eq] at hR
  obtain ⟨R₀, -, -, hsp⟩ := hR
  have hle := ((hb.spec_iff).1 hsp).2.1
  apply hdom.1
  apply hle
  set S : Subalgebra k B.K := Algebra.adjoin k (((R₀.map i : Set B.K) ∪ Set.range (fun _ : Unit => T)) ∪
    ⋃ a : Unit, (fun f => i f / T) '' powIdeal A.F.π N R₀)
  have hTS : T ∈ S := Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩))
  have hint : IsIntegral S T := by
    have := isIntegral_algebraMap (R := S) (A := B.K) (x := ⟨T, hTS⟩)
    simpa using this
  exact Algebra.subset_adjoin hint

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.ballFamilyCodimLE_of_codimLEAtNonunitCenter (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hlf : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hCodimZeroOfUnitRadius : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimZeroOfUnitRadius k) (hrtc : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt k)
    (hstep : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.CodimLEAtNonunitCenter k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE k := by
  intro A B i T N s V C c J' c' E m hset happ hcod hE hEpr hyp u hu
  obtain ⟨z, hz, hcz⟩ := hu.2.2
  by_cases hT : Desingularization.LogRegularModels.IsUnitIn z T
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLE_of_isUnit_ballCoordinate hM hCodimZeroOfUnitRadius happ m u hu z hz hcz hT
  · have hTz : T ∈ z := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_of_isBallLocalization hb hset hz
    have hlt : u.v T < 1 := ((hcz.2 T hTz).2).2 hT
    have hat := hstep A B i T N s V C c J' c' E m hset happ hcod hE hEpr u hu z hz hcz hT hlt
      (hyp z hz u (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_tube_of_hasCenter hlf hset.loc hu hcz) hlt)
    exact hrtc B.K B.j C C.X C.X c' C.X (hM.self C).1 (isOpenIn_self C.var) C.inv (Or.inl rfl) u hu z hz hcz m hat

end Desingularization.SemistableReduction.BallFamilies.BallCodimension
