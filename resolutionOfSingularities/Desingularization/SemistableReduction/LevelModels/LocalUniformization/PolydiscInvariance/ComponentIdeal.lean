import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinUnitInverses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {G : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) :
    r * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  exact Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

theorem mul_mem_span_image_mul_right {R : Subalgebra vk.integer K} {G : Set K} {x : K} (c : K) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) :
    x * c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R ((fun y => y * c) '' G) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  rw [SetLike.mem_coe] at *
  induction hx using span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ a b => rw [add_mul]; exact add_mem a b
  | smul r y _ a =>
    have e : (r • y) * c = r • (y * c) := by
      show ((r : K) * y) * c = (r : K) * (y * c); ring
    rw [e]; exact smul_mem _ r a

theorem isHomogeneous_pow {j : ℕ} {G : TorusGrading vk K j} {a : K} (ha : CommutativeAlgebra.IsHomogeneous G a) (n : ℕ) : CommutativeAlgebra.IsHomogeneous G (a ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using G.one⟩
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨l, hl⟩ := ih
    obtain ⟨l', hl'⟩ := ha
    exact ⟨l + l', G.mul l l' _ _ hl hl'⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

def componentIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (Φ : IdealSheaf vk B.K) (d : ι → ℕ) :
    IdealSheaf vk A.K :=
  fun R => {g | g ∈ R ∧ ∀ R'' ∈ B.variety, R.map (i.restrictScalars vk.integer) ≤ R'' → i g * ∏ t, v t ^ d t ∈ Φ R''}

theorem map_le_cubeChartOfGenerator {baseChart : Subalgebra vk.integer A.K} {g : A.K} : baseChart.map (i.restrictScalars vk.integer) ≤ BallFamilies.cubeChartOfGenerator i baseChart g v N := by
  intro x hx
  apply le_normalization
  exact Algebra.subset_adjoin (Or.inl (Or.inl hx))

theorem mul_mem_of_isCoherentIdealSheaf (L : AlgebraicLemmas vk) {Φ : IdealSheaf vk B.K} (hΦi : IsCoherentIdealSheaf B.variety Φ) {Q : Subalgebra vk.integer B.K} (hQ : Q ∈ B.variety) {r x : B.K}
    (hr : r ∈ Q) (hx : x ∈ Φ Q) : r * x ∈ Φ Q := by
  have e := (L.idls.at_pt (isOpenSubspace_self L B.F.var) hΦi hQ).2.1
  rw [← e]; exact mul_mem_span hr (by rw [e]; exact hx)

theorem exists_generators_componentIdeal (L : AlgebraicLemmas vk) (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) (hc : IsCube A B i v N) {Φ : IdealSheaf vk B.K} (hΦi : IsCoherentIdealSheaf B.variety Φ)
    (hΦv : B.F.G.IsHomogeneousIdeal B.variety Φ) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.variety, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.variety, R.map (i.restrictScalars vk.integer) ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'')
    {baseChart : Subalgebra vk.integer A.K} {g : A.K} (hA : IsInvariantPrincipalChart A baseChart g) :
    ∃ S, CommutativeAlgebra.IsGeneratedOn baseChart (componentIdeal A B i v Φ d) S ∧ (∀ f ∈ S, CommutativeAlgebra.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
  classical
  obtain ⟨hCc, hCsub, hCi, hCge, hCpts⟩ := cubeChartOfGenerator_isAffineChart_and_dominates L hCubeChartsOverPrincipal hc hA
  obtain ⟨S, -, ⟨hSC, hSgen⟩, hShom, -, -⟩ := L.idls.inv_fin hΦi hΦv hCc hCi hCsub
  set C := BallFamilies.cubeChartOfGenerator i baseChart g v N
  set vd := ∏ t, v t ^ d t
  have char : ∀ a : A.K, (∀ R'' ∈ B.variety, baseChart.map (i.restrictScalars vk.integer) ≤ R'' → i a * vd ∈ Φ R'') → i a * vd ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C S := by
    intro a h; rw [L.base.span_local]; intro Q hQ; rw [← hSgen Q hQ]; exact h Q (hCsub hQ) (hCge Q hQ)
  set Mh := {a | a ∈ baseChart ∧ i a * vd ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C S ∧ CommutativeAlgebra.IsHomogeneous A.F.G a}
  have hdec : ∀ a ∈ baseChart, i a * vd ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span C S → a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span baseChart Mh := by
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
    show _ ∈ (Submodule.span baseChart Mh : Set A.K)
    rw [SetLike.mem_coe]
    refine Submodule.sum_mem _ (fun l hl => subset_span ?_)
    refine ⟨(hc' l).2, ?_, ⟨l, (hc' l).1⟩⟩
    rw [← hc'W]; exact hcomp (W l) (Finset.mem_image_of_mem W hl)
  refine ⟨Mh, ⟨fun a ha => ha.1, fun R1 hR1 => ?_⟩, fun a ha => ha.2.2, ?_⟩
  · have hA0R1 := le_of_mem_spec L hR1
    apply Set.Subset.antisymm
    · rintro x ⟨hx, hxc⟩
      obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hR1).2
      obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
      have hb0 : i b ≠ 0 := by simpa using hbU.2.1
      have hloc : ∀ Q ∈ spec C, R1.map (i.restrictScalars vk.integer) ≤ Q → i a * vd ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span Q S := by
        intro Q hQ hle
        rw [← hSgen Q hQ]
        have h1 := hxc Q (hCsub hQ) hle
        have e : i a * vd = i b * (i (a / b) * vd) := by rw [map_div₀]; field_simp
        rw [e]
        exact mul_mem_of_isCoherentIdealSheaf L hΦi (hCsub hQ) (hle ⟨b, hA0R1 hb, rfl⟩) h1
      obtain ⟨s, hs, hsU, hsx⟩ := exists_mul_mem_span_of_forall_mem_span L.base hR1 map_le_cubeChartOfGenerator hloc
      have hm : s * a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span baseChart Mh := hdec (s * a) (baseChart.mul_mem hs ha) (by rw [map_mul, mul_assoc]; exact hsx)
      have hsb : IsUnitIn R1 (s * b) := isUnitIn_mul hsU hbU
      have e : a / b = (s * b)⁻¹ * (s * a) := by
        have := hsU.2.1; have := hbU.2.1; field_simp
      rw [e]
      exact mul_mem_span hsb.2.2 (span_subset_span_of_le hA0R1 hm)
    · intro x hx
      refine ⟨span_subset_of_subset (by intro y hy; exact hA0R1 hy.1) hx, fun R'' hR'' hle => ?_⟩
      have hspec := hCpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hle)
      have h2 : i x * vd ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' ((fun y => y * vd) '' (i '' Mh)) := mul_mem_span_image_mul_right vd (map_mem_span_image i hle hx)
      rw [← (L.idls.at_pt (isOpenSubspace_self L B.F.var) hΦi hR'').2.1]
      refine span_subset_span_of_subset ?_ h2
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      apply mem_span_of_mem
      rw [hSgen R'' hspec.1]
      exact span_subset_span_of_le (le_of_mem_spec L hspec.1) hm.2.1
  · obtain ⟨K0, hK0⟩ := hcos
    refine ⟨g ^ K0, ⟨baseChart.pow_mem hA.gmem _, char _ ?_, isHomogeneous_pow hA.hom _⟩, pow_ne_zero _ hA.g0⟩
    intro R'' hR'' hle
    obtain ⟨-, R, hR, hd⟩ := hCpts R'' hR'' hle
    have hgR : g ∈ A.F.π R := by rw [hA.pi R hR]; exact mem_span_singleton_self R g
    exact hK0 R (hA.sub hR) g hgR R'' hR'' hd.1
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
