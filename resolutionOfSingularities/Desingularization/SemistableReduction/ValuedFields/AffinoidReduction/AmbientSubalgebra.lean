import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FrameSetMembership
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def ambientSubalgebra (T : ReductionSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_subalgebra (T : ReductionSetting p η n n' j) : (ambientSubalgebra T : Set P) = T.ambientAlgebra := rfl

lemma isClosed_subalgebra (T : ReductionSetting p η n n' j) : IsClosed (ambientSubalgebra T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma base_le_subalgebra (T : ReductionSetting p η n n' j) : ∀ c ∈ T.K', c ∈ ambientSubalgebra T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

lemma ringEval_eq_evalAt (T : ReductionSetting p η n n' j) {M : ℕ} (x : Fin M → P) (c : MvPowerSeries (Fin M) T.K') :
    evalRing T.K'.subtype x c = evalAt x (MvPowerSeries.map T.K'.subtype c) := by
  simp only [evalRing, evalAt, monomialRing, MvPowerSeries.coeff_map]

variable [CompleteSpace P] [CharP P p]

theorem isIrreducible (hI : IdempotentLifting.{u} p) (hPolyIndep : PolynomialIndependent.{u} p) (T : ReductionSetting p η n n' j) {M m s : ℕ}
    (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ ambientSubalgebra T)
    (yt : Fin m → MvPolynomial (Fin M) T.K')
    (hE1 : ∀ a, x a ∈ termSet p T.K'.subtype x T.u yt)
    (haff : ∀ z ∈ T.ambientAlgebra, MemTateAlgebra T.K' x ‖z‖ z)
    (w : Fin m → P) (b : Fin s → P) (hGw : GaussLemma T.K' w) (hwA : ∀ l, w l ∈ ambientSubalgebra T)
    (hb : ∀ i, b i ∈ ambientSubalgebra T)
    (hdec : ∀ z ∈ T.ambientAlgebra, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' w ‖z‖ (c i)) ∧ z = ∑ i, c i * b i) :
    ∃ (s' : ℕ) (G : Fin s' → MvPolynomial (Fin M) T.K') (ε : ℝ), 0 < ε ∧
      (∀ l, ‖MvPolynomial.eval₂ T.K'.subtype x (G l)‖ ≤ ε) ∧ IsRestrictedCoeff T.K'.subtype x G ε := by
  classical
  have hK := isClosed_subfield T
  have hKA := base_le_subalgebra T
  have hwn : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hcl : Subring.closure ((T.K' : Set P) ∪ Set.range x) ≤ ambientSubalgebra T := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨a, rfl⟩)
    · exact hKA z hz
    · exact hxA a
  have hyA : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (yt l) ∈ ambientSubalgebra T := fun l =>
    hcl (eval_mem_closure T x (yt l))
  have hInA : ∀ z ρ, MemTateAlgebra T.K' w ρ z → z ∈ ambientSubalgebra T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := affine_toRestrictedSeries T.K' w h
    exact affine_mem T.K' w hwn (ambientSubalgebra T) (isClosed_subalgebra T) hwA hKA f
  have hInAx : ∀ z ρ, MemTateAlgebra T.K' x ρ z → z ∈ ambientSubalgebra T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := affine_toRestrictedSeries T.K' x h
    exact affine_mem T.K' x hx (ambientSubalgebra T) (isClosed_subalgebra T) hxA hKA f
  have hspan : ∀ z ∈ ambientSubalgebra T, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → P, (∀ I J, c I J ∈ ambientSubalgebra T) ∧
      z = ∑ I, ∑ J, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun i => (T.u i : P)) I *
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) J * c I J ^ p := by
    intro z hz
    obtain ⟨f, -, rfl⟩ := affine_toRestrictedSeries T.K' x (haff z hz)
    obtain ⟨t, ht, hdc⟩ := exists_decomposition (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) T.opb hE1
      (isRestricted_series f)
    have := hdc P T.K'.subtype x (fun c => le_rfl) (by rw [norm_one]) hx (fun G hG => hG)
    refine ⟨fun I L => evalRing T.K'.subtype x (t I L), fun I L => ?_, ?_⟩
    · exact affine_mem T.K' x hx (ambientSubalgebra T) (isClosed_subalgebra T) hxA hKA (mkExtension (t I L) (ht I L))
    · rw [show tateEval T.K'.subtype x f = evalRing T.K'.subtype x (series f) from rfl, this]
      simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod]
  have hE2 := hPolyIndep P T.K' (ambientSubalgebra T) j m s T.u w (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) b
    hK T.opb hGw hInA hb hyA
    (fun z hz => by obtain ⟨c, hc, e⟩ := hdec z hz; exact ⟨c, fun i => ⟨_, hc i⟩, e⟩) hspan
  obtain ⟨s', G, ε, hε, hGK, hGε, hR⟩ := hI P T.K' j M m T.u x
    (fun l => MvPolynomial.map T.K'.subtype (yt l)) hK
    (fun r hr => by obtain ⟨c, hc, h⟩ := T.P₀_onto r hr; exact ⟨c, T.le₁ hc, h⟩) T.opb hx
    (fun l I => by simp [MvPolynomial.coeff_map])
    (fun a => by
      obtain ⟨s0, hs0⟩ := hE1 a
      refine ⟨fun I J => MvPolynomial.map T.K'.subtype (s0 I J), fun I J α => by
        simp [MvPolynomial.coeff_map], ?_⟩
      rw [hs0]
      simp [MvPolynomial.eval_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial, map_prod])
    (fun c hc h0 => hE2 c (fun I J => by obtain ⟨ρ, hρ⟩ := hc I J; exact hInAx _ _ hρ)
      (by simpa [MvPolynomial.eval_map] using h0))
  choose Gk hGk using fun l => exists_polynomial_lift T.K' (G l) (hGK l)
  have hGe : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (Gk l) = MvPolynomial.eval x (G l) := fun l => by
    rw [← hGk l, MvPolynomial.eval_map]
  refine ⟨s', Gk, ε, hε, fun l => by rw [hGe]; exact hGε l, ?_⟩
  intro R _ _ _ φ z hφ h1 hz hrel hGb c hc hc0
  have := hR R φ z hφ h1 hz hrel (fun l Gk' hGk' => by
    have : Gk' = Gk l := MvPolynomial.map_injective _ Subtype.val_injective (hGk'.trans (hGk l).symm)
    rw [this]; exact hGb l) c hc (by rw [← ringEval_eq_evalAt]; exact hc0)
  exact this.tsum_eq

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
