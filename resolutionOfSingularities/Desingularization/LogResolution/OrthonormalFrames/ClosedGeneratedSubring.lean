import Desingularization.LogResolution.OrthonormalFrames.SpanRangeSubring
import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] {η : K →ₐ[k] P} {n n' j : ℕ}

def closedGeneratedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : (closedGeneratedSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma isClosed_closedGeneratedSubring (T : UltrametricSetting p η n n' j) : IsClosed (closedGeneratedSubring T : Set P) :=
  Subring.isClosed_topologicalClosure _

lemma mem_closedGeneratedSubring_of_mem_coeffField (T : UltrametricSetting p η n n' j) : ∀ c ∈ T.K', c ∈ closedGeneratedSubring T := fun c hc =>
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hc))

lemma evalSeriesVia_eq_evalTsum_map (T : UltrametricSetting p η n n' j) {M : ℕ} (x : Fin M → P) (c : MvPowerSeries (Fin M) T.K') :
    evalSeriesVia T.K'.subtype x c = Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map T.K'.subtype c) := by
  simp only [evalSeriesVia, Desingularization.NonarchimedeanAnalysis.evalTsum, monomialValue, MvPowerSeries.coeff_map]

variable [CompleteSpace P] [CharP P p]

theorem exists_restrictedRelationsTransfer (hI : KernelInSqAddPolyRelations.{u} p) (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) (T : UltrametricSetting p η n n' j) {M m s : ℕ}
    (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ closedGeneratedSubring T)
    (yt : Fin m → MvPolynomial (Fin M) T.K')
    (hE1 : ∀ a, x a ∈ pBasisPowerSpan p T.K'.subtype x T.u yt)
    (haff : ∀ z ∈ T.adjoinRangeClosure, MemTateAlgebra T.K' x ‖z‖ z)
    (w : Fin m → P) (b : Fin s → P) (hGw : IsGaussVariables T.K' w) (hwA : ∀ l, w l ∈ closedGeneratedSubring T)
    (hb : ∀ i, b i ∈ closedGeneratedSubring T)
    (hdec : ∀ z ∈ T.adjoinRangeClosure, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' w ‖z‖ (c i)) ∧ z = ∑ i, c i * b i) :
    ∃ (s' : ℕ) (G : Fin s' → MvPolynomial (Fin M) T.K') (ε : ℝ), 0 < ε ∧
      (∀ l, ‖MvPolynomial.eval₂ T.K'.subtype x (G l)‖ ≤ ε) ∧ RestrictedRelationsTransfer T.K'.subtype x G ε := by
  classical
  have hK := isClosed_coeffField T
  have hKA := mem_closedGeneratedSubring_of_mem_coeffField T
  have hwn : ∀ l, ‖w l‖ ≤ 1 := hGw.1
  have hcl : Subring.closure ((T.K' : Set P) ∪ Set.range x) ≤ closedGeneratedSubring T := by
    rw [Subring.closure_le]
    rintro z (hz | ⟨a, rfl⟩)
    · exact hKA z hz
    · exact hxA a
  have hyA : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (yt l) ∈ closedGeneratedSubring T := fun l =>
    hcl (eval₂_mem_closure T x (yt l))
  have hInA : ∀ z ρ, MemTateAlgebra T.K' w ρ z → z ∈ closedGeneratedSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' w h
    exact eval_mem_of_isClosed_subring T.K' w hwn (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hwA hKA f
  have hInAx : ∀ z ρ, MemTateAlgebra T.K' x ρ z → z ∈ closedGeneratedSubring T := fun z ρ h => by
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' x h
    exact eval_mem_of_isClosed_subring T.K' x hx (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hxA hKA f
  have hspan : ∀ z ∈ closedGeneratedSubring T, ∃ c : (Fin j → Fin p) → (Fin m → Fin p) → P, (∀ I J, c I J ∈ closedGeneratedSubring T) ∧
      z = ∑ I, ∑ J, evalMonomial (fun i => (T.u i : P)) I *
        evalMonomial (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) J * c I J ^ p := by
    intro z hz
    obtain ⟨f, -, rfl⟩ := exists_eval_eq_of_memTateAlgebra T.K' x (haff z hz)
    obtain ⟨t, ht, hdc⟩ := exists_isRestricted_evalSeriesVia_eq_sum_pow (ι := T.K'.subtype) (x := x) (u := T.u) (yt := yt) T.opb hE1
      (isRestricted_toSeries f)
    have := hdc P T.K'.subtype x (fun c => le_rfl) (by rw [norm_one]) hx (fun G hG => hG)
    refine ⟨fun I L => evalSeriesVia T.K'.subtype x (t I L), fun I L => ?_, ?_⟩
    · exact eval_mem_of_isClosed_subring T.K' x hx (closedGeneratedSubring T) (isClosed_closedGeneratedSubring T) hxA hKA (mk (t I L) (ht I L))
    · rw [show eval T.K'.subtype x f = evalSeriesVia T.K'.subtype x (toSeries f) from rfl, this]
      simp [evalMonomial, map_prod]
  have hE2 := hMonomialsIndep P T.K' (closedGeneratedSubring T) j m s T.u w (fun l => MvPolynomial.eval₂ T.K'.subtype x (yt l)) b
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
      simp [MvPolynomial.eval_map, evalMonomial, map_prod])
    (fun c hc h0 => hE2 c (fun I J => by obtain ⟨ρ, hρ⟩ := hc I J; exact hInAx _ _ hρ)
      (by simpa [MvPolynomial.eval_map] using h0))
  choose Gk hGk using fun l => exists_map_subtype_eq_of_coeff_mem T.K' (G l) (hGK l)
  have hGe : ∀ l, MvPolynomial.eval₂ T.K'.subtype x (Gk l) = MvPolynomial.eval x (G l) := fun l => by
    rw [← hGk l, MvPolynomial.eval_map]
  refine ⟨s', Gk, ε, hε, fun l => by rw [hGe]; exact hGε l, ?_⟩
  intro R _ _ _ φ z hφ h1 hz hrel hGb c hc hc0
  have := hR R φ z hφ h1 hz hrel (fun l Gk' hGk' => by
    have : Gk' = Gk l := MvPolynomial.map_injective _ Subtype.val_injective (hGk'.trans (hGk l).symm)
    rw [this]; exact hGb l) c hc (by rw [← evalSeriesVia_eq_evalTsum_map]; exact hc0)
  exact this.tsum_eq

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
