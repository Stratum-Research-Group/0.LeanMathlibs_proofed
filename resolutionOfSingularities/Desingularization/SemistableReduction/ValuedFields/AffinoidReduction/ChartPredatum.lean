import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IdentitySubstitution
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.CompositumNorm
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InitialCharts
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma rank_le [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {v : Valuation K ℝ≥0} (hv : IsValuedFunctionFieldOverGround k v) {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (hB : LargeAction k P) (ι : K →ₐ[k] P) (hι : ∀ g, ‖ι g‖ = v g) :
    ((rationalRank k v + residueTranscendenceDegree k v : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k K := by
  haveI : Algebra.EssFiniteType k K := hv.1
  obtain ⟨r, s, c, -, -, h3, hr, hs⟩ :=
    Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.abhyankar_inequality (vC := v.comap (algebraMap k K)) (v := v) (fun _ => rfl)
  have er : rationalRank k v = r := by rw [hr]; rfl
  have es : residueTranscendenceDegree k v = s := by rw [hs]; rfl
  rw [er, es, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.trdeg_eq h3]
  exact_mod_cast Nat.le_add_right (r + s) c

lemma transcendenceDegree_eq {n : ℕ} {t : Fin n → K} (ht : IsSeparatingBasis k t) :
    (n : Cardinal.{u}) = Algebra.trdeg k K := by
  have hb : IsTranscendenceBasis k t := by
    refine ht.1.isTranscendenceBasis_iff_isAlgebraic.2 ?_
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) K :=
      ⟨fun g => (ht.2 g).isIntegral.isAlgebraic⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this

lemma exists_large_index (hB : HullDynamics.largeExtension k) {v : Valuation K ℝ≥0} (hv : IsValuedFunctionFieldOverGround k v) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
      LargeAction k P ∧ ∀ g, ‖ι g‖ = v g := by
  let φ : K →+* ValuedFieldExtensions.AmbientCompletion.BaseField v := (WithAbs.equiv (ValuedFieldExtensions.AmbientCompletion.absoluteValue v)).symm.toRingHom
  let _ : Algebra k (ValuedFieldExtensions.AmbientCompletion.BaseField v) := (φ.comp (algebraMap k K)).toAlgebra
  obtain ⟨Q, i1, i2, i3, i, hQ, hI, -⟩ := hB (ValuedFieldExtensions.AmbientCompletion.BaseField v) 0
  let ι : K →ₐ[k] Q :=
    { (i : ValuedFieldExtensions.AmbientCompletion.BaseField v →+* Q).comp φ with commutes' := fun c => i.commutes c }
  refine ⟨Q, i1, i2, i3, ι, hQ, fun g => ?_⟩
  change ‖i (φ g)‖ = _
  rw [hI]
  rfl
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n : ℕ}

noncomputable def chartPredatum (ι : K →ₐ[k] P) (t : Fin n → K) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P)
    (hΦ : IsValuationCompatible p ι Φ) : ChartPredatum p ι t n where
  M := ⊤
  a := 0
  pow_mem _ := IntermediateField.mem_top
  base_mem _ := IntermediateField.mem_top
  Φ := Φ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  vc :=
    { const := fun h => hΦ.const h.1
      contr := fun h I => hΦ.contr h.1 I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, h1, h2⟩ := hΦ.gen N m c hc
        exact ⟨r, fun s => ⟨h s, IntermediateField.mem_top⟩, a, h1, h2⟩ }
  base m := fun _ _ m' _ => m'.2

lemma index_eq_top {ι : K →ₐ[k] P} {t : Fin n → K} (S : ChartPredatum p ι t n) : S.ideal := by
  classical
  have : IsEmpty (valuationVector n n) := ⟨fun l => absurd l.2 (not_le.2 l.1.2)⟩
  refine ⟨isEmptyElim, fun l => isEmptyElim l, fun G I => ⟨0, ?_⟩⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty G]
  simp [MvPowerSeries.algebraMap_apply]
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InitialCharts
