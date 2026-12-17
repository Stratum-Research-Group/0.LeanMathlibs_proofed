import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.CharacterTwistPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators



universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

namespace GradedTwist

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
  (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (A : Subalgebra k K) {O : Type u} [CommRing O]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.homogeneousPiece (l : Fin j → ℤ) : Submodule k K := G.pc l ⊓ Subalgebra.toSubmodule A

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.iSupIndep_homogeneousPiece : iSupIndep (homogeneousPiece G A) := G.indep.mono (fun _ => inf_le_left)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.iSup_homogeneousPiece_le : (⨆ l, homogeneousPiece G A l) ≤ Subalgebra.toSubmodule A := iSup_le fun _ => inf_le_right

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.sumOfPieces : (Π₀ l, homogeneousPiece G A l) →ₗ[k] K := DFinsupp.lsum ℕ (fun l => (homogeneousPiece G A l).subtype)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.sumOfPieces_injective : Function.Injective (sumOfPieces G A) := (iSupIndep_homogeneousPiece G A).dfinsupp_lsum_injective

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.sumOfPieces_surjective (hA : G.IsGradedSubalgebra A) (f : A) : ∃ d, sumOfPieces G A d = f :=
  (Submodule.mem_iSup_iff_exists_dfinsupp _ _).1 (hA f.2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistOnPiece (φ : A →+* O) (χ : (Fin j → ℤ) → O) (l : Fin j → ℤ) : homogeneousPiece G A l →+ O where
  toFun x := φ ⟨x, (Submodule.mem_inf.1 x.2).2⟩ * χ l
  map_zero' := by
    change φ 0 * χ l = 0
    simp
  map_add' x y := by
    rw [← add_mul, ← map_add]
    rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedSum (φ : A →+* O) (χ : (Fin j → ℤ) → O) : (Π₀ l, homogeneousPiece G A l) →+ O :=
  DFinsupp.sumAddHom (twistOnPiece G A φ χ)

variable {G A}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun (hA : G.IsGradedSubalgebra A) (φ : A →+* O) (χ : (Fin j → ℤ) → O) (f : A) : O :=
  twistedSum G A φ χ (Classical.choose (sumOfPieces_surjective G A hA f))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_eq_twistedSum (hA : G.IsGradedSubalgebra A) (φ : A →+* O) (χ : (Fin j → ℤ) → O) (f : A) (d : Π₀ l, homogeneousPiece G A l)
    (hd : sumOfPieces G A d = f) : twistedFun hA φ χ f = twistedSum G A φ χ d := by
  unfold twistedFun
  rw [sumOfPieces_injective G A ((Classical.choose_spec (sumOfPieces_surjective G A hA f)).trans hd.symm)]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add (hA : G.IsGradedSubalgebra A) (φ : A →+* O) (χ : (Fin j → ℤ) → O) (f f' : A) :
    twistedFun hA φ χ (f + f') = twistedFun hA φ χ f + twistedFun hA φ χ f' := by
  obtain ⟨d, hd⟩ := sumOfPieces_surjective G A hA f
  obtain ⟨d', hd'⟩ := sumOfPieces_surjective G A hA f'
  rw [twistedFun_eq_twistedSum hA φ χ f d hd, twistedFun_eq_twistedSum hA φ χ f' d' hd', twistedFun_eq_twistedSum hA φ χ (f + f') (d + d')
    (by rw [map_add, hd, hd']; rfl), map_add]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_zero (hA : G.IsGradedSubalgebra A) (φ : A →+* O) (χ : (Fin j → ℤ) → O) : twistedFun hA φ χ 0 = 0 := by
  rw [twistedFun_eq_twistedSum hA φ χ 0 0 (by rw [map_zero]; rfl), map_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component (hA : G.IsGradedSubalgebra A) (φ : A →+* O) (χ : (Fin j → ℤ) → O) (w : Fin j → ℤ) (f : A)
    (hf : (f : K) ∈ G.pc w) : twistedFun hA φ χ f = φ f * χ w := by
  have hm : (f : K) ∈ homogeneousPiece G A w := Submodule.mem_inf.2 ⟨hf, f.2⟩
  rw [twistedFun_eq_twistedSum hA φ χ f (DFinsupp.single w ⟨f, hm⟩) (by simp [sumOfPieces])]
  simp [twistedSum, twistOnPiece]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.induction_on_homogeneous (hA : G.IsGradedSubalgebra A) (P : A → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hh : ∀ l (a : A), (a : K) ∈ G.pc l → P a) (a : A) : P a := by
  have key : ∀ (x : K) (hx : x ∈ ⨆ l, homogeneousPiece G A l), P ⟨x, iSup_homogeneousPiece_le G A hx⟩ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem l x hx => exact hh l _ (Submodule.mem_inf.1 hx).1
    | zero => exact h0
    | add x y hx hy ihx ihy => exact hadd _ _ ihx ihy
  exact key a (hA a.2)

end GradedTwist

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsCharacterTwistOnInvariantSubalgebra_of_decomposition (_hd : HomogeneousDecompositionInInvariant.{u}) (O : Type u) [CommRing O] : ExistsCharacterTwistOnInvariantSubalgebra O := by
  intro k K _ _ _ j G A φ χ hA h0 hχ
  refine ⟨RingHom.mk (MonoidHom.mk (OneHom.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun hA φ χ) ?_) ?_) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_zero hA φ χ) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add hA φ χ),
    fun w f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component hA φ χ w f hf⟩
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component hA φ χ 0 1 G.one, map_one, h0, mul_one]
  · show ∀ a b : A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun hA φ χ (a * b) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun hA φ χ a * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun hA φ χ b
    intro a
    induction a using Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.induction_on_homogeneous hA with
    | h0 => intro b; simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_zero]
    | hadd a a' ha ha' => intro b; rw [add_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add, ha, ha', add_mul]
    | hh l a hal =>
      intro b
      induction b using Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.induction_on_homogeneous hA with
      | h0 => simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_zero]
      | hadd b b' hb hb' => rw [mul_add, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_add, hb, hb', mul_add]
      | hh m b hbm =>
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component hA φ χ l a hal, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component hA φ χ m b hbm,
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.GradedTwist.twistedFun_of_mem_component hA φ χ (l + m) (a * b) (G.mul l m a b hal hbm), map_mul, hχ]
        ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
