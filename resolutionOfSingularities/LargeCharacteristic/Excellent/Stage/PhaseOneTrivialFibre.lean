import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Stage.Points
import LargeCharacteristic.Stage.PhaseOneTrivialFibre
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist
import LargeCharacteristic.Excellent.Stage.Points

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

namespace LargeCharacteristic.Excellent

section Fibre

variable {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)

end Fibre

section Centre

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem trivialFibre_centreIdeal_not_le [IsNoetherianRing R] [Fact (IsExcellentRing R)]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt (st := st) I q hq)
    (hmu : 1 < ioMu io₀) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ x ∈ Z, ¬ (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).comap (algebraMap R st.algebra) ≤ x := by
  classical
  intro x hx
  obtain ⟨hxp, -⟩ := hreg x hx
  have := phaseOneSigma_isNoetherianRing st hS1
  set s := AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀ with hs
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s
  obtain ⟨hmin, -⟩ := phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle
  have hex : ∀ n, n ∈ s.minimalPrimes → ∃ b : R, b ∉ x ∧ ∃ K : ℕ, ∀ _ : n.IsPrime,
      algebraMap st.algebra (Localization.AtPrime n) (algebraMap R st.algebra (b ^ K)) ∈
        I.ideal (Localization.AtPrime n) a := by
    intro n hn
    have : n.IsPrime := hn.1.1
    obtain ⟨hq, hnpt, hnio, -⟩ := hmin hn
    have hnot : ¬ n.comap (algebraMap R st.algebra) ≤ x := by
      intro hyx
      have hyZ := hZ x hx _ inferInstance hyx
      obtain ⟨_, hRy⟩ := hreg _ hyZ
      have hOn := trivialFibre_isRegularLocalRing st hS1 n hnpt.2.1 (hS4 _ hyZ) hRy
      have hE := heft n hnpt
      have h1 : I.mu (Localization.AtPrime n) = 1 := (I.reg _ hE).2 hOn
      have h2 : ioMu io₀ = I.mu (Localization.AtPrime n) := by
        rw [← hnio]
        rfl
      omega
    obtain ⟨b, hbn, hbx⟩ := Set.not_subset.1 hnot
    obtain ⟨K, hK⟩ :=
      phaseOneSigma_pow_mem_of_minimal I st io₀ ep₀ hS1 hS5 heft hle ha ha' n hn _ hbn
    exact ⟨b, hbx, K, fun _ => by rw [map_pow]; exact hK⟩
  choose! b hb K hK using hex
  set u := ∏ n ∈ hfin.toFinset, b n ^ K n with hu
  have hux : u ∉ x := by
    have := hxp
    intro hmem
    obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hb n (hfin.mem_toFinset.1 hnF) (hxp.mem_of_pow_mem _ hn')
  have huC : algebraMap R st.algebra u ∈ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a := by
    rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
    intro n _ hn
    rw [hu, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hn), map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (hK n hn ‹_›)
  exact fun hle' => hux (hle' huC)

end Centre

end LargeCharacteristic.Excellent

end
