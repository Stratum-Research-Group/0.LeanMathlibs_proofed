import Desingularization.SemistableReduction.InitialFrames.FrobeniusSpan
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def adjoinClosureSubring (T : TangentSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_adjoinClosureSubring (T : TangentSetting p η n n' j) : (adjoinClosureSubring T : Set P) = T.adjoinClosure := rfl

lemma isClosed_adjoinClosureSubring (T : TangentSetting p η n n' j) : IsClosed (adjoinClosureSubring T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma mem_adjoinClosureSubring_of_mem_coeffField (T : TangentSetting p η n n' j) : ∀ c ∈ T.K', c ∈ adjoinClosureSubring T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

lemma evalSeries_eq_evalAt_map (T : TangentSetting p η n n' j) {M : ℕ} (x : Fin M → P) (c : MvPowerSeries (Fin M) T.K') :
    evalSeries T.K'.subtype x c = Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map T.K'.subtype c) := by
  simp only [evalSeries, Desingularization.NonarchimedeanAnalysis.evalTsum, monomialValue, MvPowerSeries.coeff_map]

variable [CompleteSpace P] [CharP P p]

theorem exists_vanishesOnRestrictedRelations (hI : KernelIdempotentRelation.{u} p) (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) (T : TangentSetting p η n n' j) {M m s : ℕ}
    (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ adjoinClosureSubring T)
    (yt : Fin m → MvPolynomial (Fin M) T.K')
    (hE1 : ∀ a, x a ∈ frobeniusSpanSet p T.K'.subtype x T.u yt)
    (haff : ∀ z ∈ T.adjoinClosure, MemTateAlgebra T.K' x ‖z‖ z)
    (w : Fin m → P) (b : Fin s → P) (hGw : IsGaussVariables T.K' w) (hwA : ∀ l, w l ∈ adjoinClosureSubring T)
    (hb : ∀ i, b i ∈ adjoinClosureSubring T)
    (hdec : ∀ z ∈ T.adjoinClosure, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' w ‖z‖ (c i)) ∧ z = ∑ i, c i * b i) :
    ∃ (s' : ℕ) (G : Fin s' → MvPolynomial (Fin M) T.K') (ε : ℝ), 0 < ε ∧
      (∀ l, ‖MvPolynomial.eval₂ T.K'.subtype x (G l)‖ ≤ ε) ∧ VanishesOnRestrictedRelations T.K'.subtype x G ε := by
  classical
  have hK := isClosed_coeffField T
  have hKA := mem_adjoinClosureSubring_of_mem_coeffField T
  have hwn : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hcl : Subring.closure ((T.K' : Set P) ∪ Set.range x) ≤ adjoinClosureSubring T := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨a, rfl⟩)
    · exact hKA z hz
    · exact hxA a
  have hyA : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (yt l) ∈ adjoinClosureSubring T := fun l =>
    hcl (eval₂_mem_closure_union_range T x (yt l))
  have hInA : ∀ z ρ, MemTateAlgebra T.K' w ρ z → z ∈ adjoinClosureSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_tateEval_eq_of_memTateAlgebra T.K' w h
    exact tateEval_mem_subring T.K' w hwn (adjoinClosureSubring T) (isClosed_adjoinClosureSubring T) hwA hKA f
  have hInAx : ∀ z ρ, MemTateAlgebra T.K' x ρ z → z ∈ adjoinClosureSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_tateEval_eq_of_memTateAlgebra T.K' x h
    exact tateEval_mem_subring T.K' x hx (adjoinClosureSubring T) (isClosed_adjoinClosureSubring T) hxA hKA f
  have hspan : ∀ z ∈ adjoinClosureSubring T, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → P, (∀ I J, c I J ∈ adjoinClosureSubring T) ∧
      z = ∑ I, ∑ J, basisMonomial (fun i => (T.u i : P)) I *
        basisMonomial (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) J * c I J ^ p := by
    intro z hz
    obtain ⟨f, -, rfl⟩ := exists_tateEval_eq_of_memTateAlgebra T.K' x (haff z hz)
    obtain ⟨t, ht, hdc⟩ := exists_evalSeries_eq_sum_pow (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) T.opb hE1
      (isRestr_toSeries f)
    have := hdc P T.K'.subtype x (fun c => le_rfl) (by rw [norm_one]) hx (fun G hG => hG)
    refine ⟨fun I L => evalSeries T.K'.subtype x (t I L), fun I L => ?_, ?_⟩
    · exact tateEval_mem_subring T.K' x hx (adjoinClosureSubring T) (isClosed_adjoinClosureSubring T) hxA hKA (mkOfIsRestr (t I L) (ht I L))
    · rw [show tateEval T.K'.subtype x f = evalSeries T.K'.subtype x (toSeries f) from rfl, this]
      simp [basisMonomial, map_prod]
  have hE2 := hMonomialsIndep P T.K' (adjoinClosureSubring T) j m s T.u w (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) b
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
      simp [MvPolynomial.eval_map, basisMonomial, map_prod])
    (fun c hc h0 => hE2 c (fun I J => by obtain ⟨ρ, hρ⟩ := hc I J; exact hInAx _ _ hρ)
      (by simpa [MvPolynomial.eval_map] using h0))
  choose Gk hGk using fun l => exists_map_subtype_eq_of_coeff_mem T.K' (G l) (hGK l)
  have hGe : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (Gk l) = MvPolynomial.eval x (G l) := fun l => by
    rw [← hGk l, MvPolynomial.eval_map]
  refine ⟨s', Gk, ε, hε, fun l => by rw [hGe]; exact hGε l, ?_⟩
  intro R _ _ _ φ z hφ h1 hz hrel hGb c hc hc0
  have := hR R φ z hφ h1 hz hrel (fun l Gk' hGk' => by
    have : Gk' = Gk l := MvPolynomial.map_injective _ Subtype.val_injective (hGk'.trans (hGk l).symm)
    rw [this]; exact hGb l) c hc (by rw [← evalSeries_eq_evalAt_map]; exact hc0)
  exact this.tsum_eq

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
