import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussSectionOfResidueIndependence
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def GaussAndValueIndependence {K : Type u} [Field K] {v : Valuation K ℝ≥0} (G : Ground p K v) {n : ℕ} (t : Fin n → K) (s e' : ℕ) : Prop :=
  ∃ e0 d0 r : ℕ, e0 + e' = G.e ∧ s = e0 + d0 + r ∧
    (∀ c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K, (∀ ab, c ab ∈ G.kap) → ∀ hc : c ≠ 0,
      v (c.sum fun ab x => x * (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) *
          ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i) =
        c.support.sup' (Finsupp.support_nonempty_iff.mpr hc)
          fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i)) ∧
    ∀ b : Fin r → ℤ, v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ b i) = 1 → b = 0

def ClosureEqOfImmediateSeparable : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (F' : Subfield E) (r : ℕ)
    (x : Fin r → E) (C : Subfield E), (∀ f ∈ F', f ≠ 0 → ‖f‖ = 1) → (∀ l, x l ≠ 0) →
    (∀ b : Fin r → ℤ, ‖intMonomial x b‖ = 1 → b = 0) →
    (C : Set E) = closure ((Subfield.closure ((F' : Set E) ∪ Set.range x)) : Set E) →
    FiniteDimensional C E → Algebra.IsSeparable C E →
    (∀ y : E, y ≠ 0 → ∃ z ∈ Subfield.closure ((F' : Set E) ∪ Set.range x), ‖y - z‖ < ‖y‖) →
    ∀ y : E, y ∈ C

variable {k p}

set_option maxHeartbeats 600000 in
theorem exists_gaussLayout_of_gaussAndValueIndependence {K P : Type u} [Field K] [NormedField P] {v : Valuation K ℝ≥0} (G : Ground p K v)
    (η : K →+* P) (hη : ∀ g, ‖η g‖ = v g) {n : ℕ} (t : Fin n → K) (s : ℕ) (hL : GaussAndValueIndependence p G t s 0) :
    ∃ d0 r : ℕ, s = G.e + d0 + r ∧
    (∀ (N : ℕ) (cf : Fin N → G.kap) (a : Fin N → Fin d0 → ℕ) (b : Fin N → Fin r → ℕ),
      Function.Injective (fun i => (a i, b i)) →
      ‖∑ i, η (cf i) * (∏ l : Fin d0, η (extendByZero t (G.e + (l : ℕ))) ^ a i l) *
        ∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖ =
        ⨆ i, ‖η (cf i)‖ * ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖) ∧
    ∀ b : Fin r → ℤ, ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b l‖ = 1 → b = 0 := by
  obtain ⟨e0, d0, r, he, hs, hG, hI⟩ := hL
  have he' : e0 = G.e := by simpa using he
  subst he'
  refine ⟨d0, r, hs, ?_, ?_⟩
  · intro N cf a b hab
    set key : Fin N → (Fin d0 →₀ ℕ) × (Fin r →₀ ℕ) := fun i =>
      (Finsupp.equivFunOnFinite.symm (a i), Finsupp.equivFunOnFinite.symm (b i)) with hkey
    have hkinj : Function.Injective key := by
      intro i j hij
      apply hab
      simp only [hkey, Prod.mk.injEq] at hij
      simp [Finsupp.equivFunOnFinite.symm.injective hij.1, Finsupp.equivFunOnFinite.symm.injective hij.2]
    set c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K := ∑ i, Finsupp.single (key i) ((cf i : G.kap) : K) with hc
    have hcapp : ∀ i, c (key i) = (cf i : K) := by
      intro i
      rw [hc, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Finsupp.single_apply, if_neg (fun h => hji (hkinj h))]
      · simp
    have hcsupp : ∀ ab, c ab ≠ 0 → ∃ i, key i = ab := by
      intro ab hab0
      by_contra hno
      push Not at hno
      apply hab0
      rw [hc, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hno i)]
    have hcmem : ∀ ab, c ab ∈ G.kap := by
      intro ab
      rw [hc, Finsupp.finsetSum_apply]
      exact Subfield.sum_mem _ fun i _ => by
        rw [Finsupp.single_apply]; split_ifs
        · exact (cf i).2
        · exact G.kap.zero_mem
    set mon : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) → K → K := fun ab x =>
      x * (∏ i : Fin d0, extendByZero t (G.e + (i : ℕ)) ^ ab.1 i) * ∏ i : Fin r, extendByZero t (G.e + d0 + (i : ℕ)) ^ ab.2 i
      with hmon
    have hsum : c.sum mon = ∑ i, mon (key i) (cf i : K) := by
      rw [hc, ← Finsupp.sum_finsetSum_index (fun ab => by simp [hmon]) (fun ab x y => by simp only [hmon]; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_single_index]
      simp [hmon]
    have hlhs : (∑ i, η (cf i) * (∏ l : Fin d0, η (extendByZero t (G.e + (l : ℕ))) ^ a i l) *
        ∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l) = η (c.sum mon) := by
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hmon, hkey, map_mul, map_prod, map_pow]
    have hxn : ∀ i, ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖ =
        (v (∏ l : Fin r, extendByZero t (G.e + d0 + (l : ℕ)) ^ (key i).2 l) : ℝ) := by
      intro i
      rw [← hη]; simp [hkey, map_prod, map_pow]
    have hcfn : ∀ i, (cf i : K) ≠ 0 → ‖η (cf i)‖ = 1 := by
      intro i h0
      rw [hη, G.triv _ (cf i).2 h0]; simp
    rw [hlhs, hη]
    by_cases hc0 : c = 0
    · have hall : ∀ i, (cf i : K) = 0 := fun i => by rw [← hcapp i, hc0]; rfl
      rw [hc0]
      simp only [Finsupp.sum_zero_index, map_zero, NNReal.coe_zero]
      have hfun : (fun i => ‖η (cf i)‖ * ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖) =
          fun _ : Fin N => (0 : ℝ) := funext fun i => by
        rw [hall i, map_zero, norm_zero, zero_mul]
      rw [hfun]; simp
    · rw [hG c hcmem hc0]
      have hbdd : BddAbove (Set.range fun i =>
          ‖η (cf i)‖ * ‖∏ l : Fin r, η (extendByZero t (G.e + d0 + (l : ℕ))) ^ b i l‖) := (Set.finite_range _).bddAbove
      apply le_antisymm
      · obtain ⟨ab, hab0, habeq⟩ := Finset.exists_mem_eq_sup' (Finsupp.support_nonempty_iff.mpr hc0)
          (fun ab => v (∏ i : Fin r, extendByZero t (G.e + d0 + (i : ℕ)) ^ ab.2 i))
        rw [habeq]
        obtain ⟨i, rfl⟩ := hcsupp ab (Finsupp.mem_support_iff.mp hab0)
        have hne : (cf i : K) ≠ 0 := by rw [← hcapp i]; exact Finsupp.mem_support_iff.mp hab0
        refine le_trans (le_of_eq ?_) (le_ciSup hbdd i)
        rw [hcfn i hne, one_mul, hxn i]
      · refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
        by_cases h0 : (cf i : K) = 0
        · rw [h0, map_zero, norm_zero, zero_mul]; exact NNReal.coe_nonneg _
        · have hmem : key i ∈ c.support := Finsupp.mem_support_iff.mpr (by rw [hcapp i]; exact h0)
          rw [hcfn i h0, one_mul, hxn i, NNReal.coe_le_coe]
          exact Finset.le_sup' (s := c.support)
            (fun ab => v (∏ i : Fin r, extendByZero t (G.e + d0 + (i : ℕ)) ^ ab.2 i)) hmem
  · intro bz hbz
    apply hI bz
    have : ‖η (∏ l : Fin r, extendByZero t (G.e + d0 + (l : ℕ)) ^ bz l)‖ = 1 := by simpa [map_prod, map_zpow₀] using hbz
    rw [hη] at this
    exact_mod_cast this

theorem existsGaussLayoutIndependentValues_of_groundFrame (hFrame6 : ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (G : Ground p K v) (n : ℕ) (t : Fin n → K)
    (s e' : ℕ), GroundFrame p G t s e' → GaussAndValueIndependence p G t s e') : ExistsGaussLayoutIndependentValues k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he _ _
  subst he
  exact exists_gaussLayout_of_gaussAndValueIndependence G η.toRingHom hη t s (hFrame6 K v G n t s 0 hF)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
