import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.OverconvergenceOfRationalApprox
import Desingularization.SemistableReduction.PthRootSeries.OverconvergenceAtGaussPoint
import Desingularization.SemistableReduction.PthRootSeries.RationalApproxOfRoot
import Desingularization.SemistableReduction.PthRootSeries.EvalLineFlow
open MvPowerSeries Filter Polynomial

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.PolynomialClosureGaussPoint

lemma evalAt_zero_eq_constantCoeff {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => (0 : P)) f = MvPowerSeries.constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push_neg at h
      exact hI (Finsupp.ext h)
    have hmono : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ => (0 : P)) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (zero_pow hm)
    rw [hmono, mul_zero]

theorem overconvergentOfGaussPointFiber_of_almostInvariant {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hI : AlmostInvariantNearPerfectClosure k p) : IsOverconvergentOfGaussPointLift k := by
  intro P _ _ _ j β i lam φ hBig hlam0 hbdd hJ hinj hflow E b₀ a hb₀ ha hsol
  classical
  haveI : IsAlgClosed P := hBig.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hBig.sph
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  set ι : P →+* E.Q := (E.i : P →+* E.Q) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := E.iso
  have hbdd' := hbdd
  choose C hC using hbdd
  set B := 1 + ‖lam‖ + ∑ m, |C m| with hBdef
  have hsum : 0 ≤ ∑ m, |C m| := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    linarith [norm_nonneg lam]
  have hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B := fun m I => by
    refine (hC m I).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m)
    rw [hBdef]
    linarith [norm_nonneg lam]
  have hlam : ‖lam‖ ≤ B := by
    rw [hBdef]
    linarith
  have hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1 := fun l I => (hflow.1 l).1 I
  have hinjQ : ∀ x x' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) →
        x = x' :=
    fun x x' hx hx' h => hinj E x x' hx hx' h
  have hflowQ := fun w hw => evalLineFlowIdentity P E.Q ι hι j β i lam φ hbdd' hflow w hw
  let E₀ : BigIsometricExtension k P := { Q := P, big := hBig, i := AlgHom.id k P, iso := fun _ => rfl }
  have hinjP : ∀ x x' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (β m)) → x = x' :=
    fun x x' hx hx' h => hinj E₀ x x' hx hx' (by
      intro m
      have e1 : MvPowerSeries.map (E₀.i : P →+* E₀.Q) (β m) = β m := by
        ext I
        simp [E₀]
      rw [e1]
      exact h m)
  have hflowP : ∀ b : P, ‖b‖ < 1 →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l))
          (β m) =
        MvPowerSeries.constantCoeff (β m) + if m = i then lam * b else 0 := by
    intro b hb
    have hw : ∀ o : Option (Fin j), ‖Option.elim o b (fun _ => (0 : P))‖ < 1 := by
      intro o
      cases o with
      | none => exact hb
      | some l => simp
    obtain ⟨h1, h2⟩ :=
      evalLineFlowIdentity P P (RingHom.id P) (fun _ => rfl) j β i lam φ hbdd' hflow _ hw
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at h1 h2
    refine ⟨h1, fun m => ?_⟩
    rw [h2 m]
    simp only [Option.elim]
    rw [evalAt_zero_eq_constantCoeff]
  exact isOverconvergent_of_rational_approx (ι := ι) hι hBig.onto β i lam φ hB1 hB hlam hJ hinjQ hflowQ hφ b₀ hb₀ a ha hsol
    (fun ε hε => approxByRationalFunctionsOfRoot_of_almostInvariant hI P j β i lam hBig hbdd' hinj E b₀ a ha hsol ε hε)
    (fun ρ₀ h0 h1 => isOverconvergent_of_rational_approx_at_gaussPoint ι hι hBig.onto β i lam φ hB1 hB hlam hJ hinjQ hinjP hflowP hφ h0 h1)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
