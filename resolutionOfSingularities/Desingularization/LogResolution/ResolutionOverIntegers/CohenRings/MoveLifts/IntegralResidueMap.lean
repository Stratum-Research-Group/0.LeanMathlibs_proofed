import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PowerSeriesEvalValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPowerSeries

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

end

noncomputable def ringHomOfInjective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (j : B →+* C)
    (hj : Function.Injective j) (g : A →+* C) (h : ∀ x, ∃ b, g x = j b) : A →+* B where
  toFun x := (h x).choose
  map_one' := hj (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' x y := hj (by rw [← (h _).choose_spec, map_mul, map_mul, ← (h x).choose_spec, ← (h y).choose_spec])
  map_zero' := hj (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' x y := hj (by rw [← (h _).choose_spec, map_add, map_add, ← (h x).choose_spec, ← (h y).choose_spec])

theorem apply_ringHomOfInjective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (j : B →+* C)
    (hj : Function.Injective j) (g : A →+* C) (h : ∀ x, ∃ b, g x = j b) (x : A) :
    j (ringHomOfInjective j hj g h x) = g x := (h x).choose_spec.symm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.nontrivial V
  have : NoZeroDivisors O := ⟨fun {a b} h => by
    have h' := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at h'
    exact h'.imp (V.eq_zero _) (V.eq_zero _)⟩
  exact NoZeroDivisors.to_isDomain O

variable {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

noncomputable def integralResidueMap (V : PerfectCompleteValuation p O) (A : Subalgebra κ K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ K) (hA : A ≤ ζ.R)
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c) : A →+* O :=
  ringHomOfInjective (algebraMap O (FractionRing O)) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj
    (ζ.η.comp (Subalgebra.inclusion hA).toRingHom) hO

theorem algebraMap_integralResidueMap (V : PerfectCompleteValuation p O) (A : Subalgebra κ K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ K) (hA : A ≤ ζ.R)
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c) (x : A) :
    algebraMap O (FractionRing O) (integralResidueMap V A ζ hA hO x) = ζ.η ⟨x, hA x.2⟩ :=
  apply_ringHomOfInjective _ _ _ hO x

theorem map_algebraMap_injective (A : Subalgebra κ K) (N : ℕ) :
    Function.Injective (MvPowerSeries.map (σ := Fin N) (algebraMap A K)) := by
  intro φ χ h
  ext d
  have := congrArg (coeff d) h
  rwa [coeff_map, coeff_map] at this

noncomputable def seriesWithCoeffsIn (A : Subalgebra κ K) {N : ℕ} (F : MvPowerSeries (Fin N) K)
    (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) F) : MvPowerSeries (Fin N) A := fun d => ⟨coeff d F, hF d⟩

theorem map_seriesWithCoeffsIn (A : Subalgebra κ K) {N : ℕ} (F : MvPowerSeries (Fin N) K)
    (hF : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) F) : MvPowerSeries.map (algebraMap A K) (seriesWithCoeffsIn A F hF) = F := by
  ext d; rw [coeff_map]; rfl

noncomputable def expansionIn (A : Subalgebra κ K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) : A →+* MvPowerSeries (Fin q.N) A :=
  ringHomOfInjective _ (map_algebraMap_injective A q.N) (q.τ.toRingHom.comp (algebraMap A K)) fun f =>
    ⟨seriesWithCoeffsIn A (q.τ f) (hco f f.2), (map_seriesWithCoeffsIn A _ _).symm⟩

theorem coeff_expansionIn (A : Subalgebra κ K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K)
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) (f : A) (d : Fin q.N →₀ ℕ) :
    ((coeff d (expansionIn A q hco f) : A) : K) = coeff d (q.τ f) := by
  have := congrArg (coeff d) (apply_ringHomOfInjective _ (map_algebraMap_injective A q.N) (q.τ.toRingHom.comp (algebraMap A K)) (fun f =>
    ⟨seriesWithCoeffsIn A (q.τ f) (hco f f.2), (map_seriesWithCoeffsIn A _ _).symm⟩) f)
  rw [coeff_map] at this
  exact this

noncomputable def expansionSeries (V : PerfectCompleteValuation p O) (A : Subalgebra κ K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ K)
    (hA : A ≤ ζ.R) (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) (f : A) : MvPowerSeries (Fin q.N) O :=
  MvPowerSeries.map (integralResidueMap V A ζ hA hO) (expansionIn A q hco f)

theorem coeff_expansionSeries (V : PerfectCompleteValuation p O) (A : Subalgebra κ K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation κ K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ K)
    (hA : A ≤ ζ.R) (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f)) (f : A) (d : Fin q.N →₀ ℕ)
    (hd : coeff d (q.τ f) ∈ ζ.R) :
    algebraMap O (FractionRing O) (coeff d (expansionSeries V A q ζ hA hO hco f)) = ζ.η ⟨coeff d (q.τ f), hd⟩ := by
  rw [expansionSeries, coeff_map, algebraMap_integralResidueMap]
  congr 1
  exact Subtype.ext (coeff_expansionIn A q hco f d)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
