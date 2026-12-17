import Desingularization.SemistableReduction.PolydiscInvariance.ExponentComponents
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.InvariantPrincipalChartCover
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (Φ : Desingularization.LogRegularModels.IdealSheaf k B.K) (d : ι → ℕ) :
    Desingularization.LogRegularModels.IdealSheaf k A.K :=
  fun R => {g | g ∈ R ∧ ∀ R'' ∈ B.space, R.map i ≤ R'' → i g * ∏ t, v t ^ d t ∈ Φ R''}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.map_le_cubeChartOfGenerator {chart : Subalgebra k A.K} {g : A.K} : chart.map i ≤ BallFamilies.cubeChartOfGenerator i chart g v N := by
  intro x hx
  apply le_normalization
  exact Algebra.subset_adjoin (Or.inl (Or.inl hx))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mul_mem_of_isCoherentIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {Φ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hΦi : Desingularization.LogRegularModels.IsCoherentIdeal B.space Φ) {Q : Subalgebra k B.K} (hQ : Q ∈ B.space) {r x : B.K}
    (hr : r ∈ Q) (hx : x ∈ Φ Q) : r * x ∈ Φ Q := by
  have e := (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isOpenSubspace_self L B.F.var) hΦi hQ).2.1
  rw [← e]; exact mul_mem_spanIn hr (by rw [e]; exact hx)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isGeneratedOn_exponentComponent_isHomogeneous (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {Φ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hΦi : Desingularization.LogRegularModels.IsCoherentIdeal B.space Φ)
    (hΦv : B.F.G.IsInvariantIdeal B.space Φ) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'')
    {chart : Subalgebra k A.K} {g : A.K} (hA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A chart g) :
    ∃ S, BirationalAlgebra.IsGeneratedOn chart (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v Φ d) S ∧ (∀ f ∈ S, BirationalAlgebra.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
  classical
  obtain ⟨hCc, hCsub, hCi, hCge, hCpts⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isAffineChart_cubeChartOfGenerator L hCubeChartsOverPrincipal hc hA
  obtain ⟨S, -, ⟨hSC, hSgen⟩, hShom, -, -⟩ := L.idls.inv_fin hΦi hΦv hCc hCi hCsub
  set C := BallFamilies.cubeChartOfGenerator i chart g v N
  set vd := ∏ t, v t ^ d t
  have char : ∀ a : A.K, (∀ R'' ∈ B.space, chart.map i ≤ R'' → i a * vd ∈ Φ R'') → i a * vd ∈ Desingularization.LogRegularModels.spanIn C S := by
    intro a h; rw [L.base.span_local]; intro Q hQ; rw [← hSgen Q hQ]; exact h Q (hCsub hQ) (hCge Q hQ)
  set Mh := {a | a ∈ chart ∧ i a * vd ∈ Desingularization.LogRegularModels.spanIn C S ∧ BirationalAlgebra.IsHomogeneous A.F.G a}
  have hdec : ∀ a ∈ chart, i a * vd ∈ Desingularization.LogRegularModels.spanIn C S → a ∈ Desingularization.LogRegularModels.spanIn chart Mh := by
    intro a ha hm
    obtain ⟨s, c, hc', rfl⟩ := L.grad.decomp hA.inv ha
    obtain ⟨σ, hσ⟩ := hc.wt
    let W : (Fin A.j → ℤ) → (Fin B.j → ℤ) := fun l b => Sum.elim l (fun t => (d t : ℤ)) (σ b)
    let Wi : (Fin B.j → ℤ) → (Fin A.j → ℤ) := fun w a => w (σ.symm (Sum.inl a))
    have hWi : ∀ l, Wi (W l) = l := by intro l; funext a; simp [W, Wi]
    let c' : (Fin B.j → ℤ) → B.K := fun w => if W (Wi w) = w then i (c (Wi w)) * vd else 0
    have hc'pc : ∀ w, c' w ∈ B.F.G.pc w := by
      intro w; simp only [c']; split_ifs with h
      · have := hσ (Wi w) (fun t => (d t : ℤ)) (c (Wi w)) (hc' (Wi w)).1
        simp only [zpow_natCast] at this
        convert this using 2
        exact h.symm
      · exact zero_mem _
    have hc'W : ∀ l, c' (W l) = i (c l) * vd := by intro l; simp only [c', hWi, if_true]
    have hsum : ∑ w ∈ s.image W, c' w = i (∑ l ∈ s, c l) * vd := by
      rw [Finset.sum_image (fun x _ y _ hxy => by rw [← hWi x, ← hWi y, hxy])]
      simp only [hc'W, map_sum, Finset.sum_mul]
    have hcomp := L.grad.comp (s.image W) c' hCi hShom hc'pc (by rw [hsum]; exact hm)
    show _ ∈ (Submodule.span chart Mh : Set A.K)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ (fun l hl => subset_span ?_)
    refine ⟨(hc' l).2, ?_, ⟨l, (hc' l).1⟩⟩
    rw [← hc'W]; exact hcomp (W l) (Finset.mem_image_of_mem W hl)
  refine ⟨Mh, ⟨fun a ha => ha.1, fun R1 hR1 => ?_⟩, fun a ha => ha.2.2, ?_⟩
  · have hA0R1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hR1
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxc⟩
      obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hR1).2
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
      have hb0 : i b ≠ 0 := by simpa using hbU.2.1
      have hloc : ∀ Q ∈ Desingularization.LogRegularModels.spec C, R1.map i ≤ Q → i a * vd ∈ Desingularization.LogRegularModels.spanIn Q S := by
        intro Q hQ hle
        rw [← hSgen Q hQ]
        have h1 := hxc Q (hCsub hQ) hle
        have e : i a * vd = i b * (i (a / b) * vd) := by rw [map_div₀]; field_simp
        rw [e]
        exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mul_mem_of_isCoherentIdeal L hΦi (hCsub hQ) (hle ⟨b, hA0R1 hb, rfl⟩) h1
      obtain ⟨s, hs, hsU, hsx⟩ := exists_unit_mul_mem_spanIn_of_forall_mem_spanIn L.base hR1 _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.map_le_cubeChartOfGenerator hloc
      have hm : s * a ∈ Desingularization.LogRegularModels.spanIn chart Mh := hdec (s * a) (chart.mul_mem hs ha) (by rw [map_mul, mul_assoc]; exact hsx)
      have hsb : Desingularization.LogRegularModels.IsUnitIn R1 (s * b) := isUnitIn_mul hsU hbU
      have e : a / b = (s * b)⁻¹ * (s * a) := by
        have := hsU.2.1; have := hbU.2.1; field_simp
      rw [e]
      exact mul_mem_spanIn hsb.2.2 (spanIn_subset_spanIn_of_le hA0R1 hm)
    · intro x hx
      refine ⟨spanIn_subset_of_subset (by intro y hy; exact hA0R1 hy.1) hx, fun R'' hR'' hle => ?_⟩
      have hspec := hCpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hle)
      have h2 : i x * vd ∈ Desingularization.LogRegularModels.spanIn R'' ((fun y => y * vd) '' (i '' Mh)) := mul_mem_spanIn_image_mul vd (map_mem_spanIn_image i hle hx)
      rw [← (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isOpenSubspace_self L B.F.var) hΦi hR'').2.1]
      refine spanIn_subset_spanIn_of_subset ?_ h2
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      apply mem_spanIn_of_mem
      rw [hSgen R'' hspec.1]
      exact spanIn_subset_spanIn_of_le (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hspec.1) hm.2.1
  · obtain ⟨K0, hK0⟩ := hcos
    refine ⟨g ^ K0, ⟨chart.pow_mem hA.gmem _, char _ ?_, isHomogeneous_pow hA.hom _⟩, pow_ne_zero _ hA.g0⟩
    intro R'' hR'' hle
    obtain ⟨-, R, hR, hd⟩ := hCpts R'' hR'' hle
    have hgR : g ∈ A.F.π R := by rw [hA.pi R hR]; exact mem_spanIn_singleton_self R g
    exact hK0 R (hA.sub hR) g hgR R'' hR'' hd.1
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
