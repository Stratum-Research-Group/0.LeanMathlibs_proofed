import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace MoveSeminorm
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg (P : UntiltPoint V k K t) (x : K) : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x * y) = P.seminorm x * P.seminorm y := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x * y, P.R.mul_mem hx hy⟩ : P.R) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul, (hCy P.ξ P.dist).2.2.1]
  push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K t) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (P.R.add_mem hx hy), dif_pos hx, dif_pos hy]
  have : (⟨x + y, P.R.add_mem hx hy⟩ : P.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, map_add]
  have h := (hCy P.ξ P.dist).2.2.2.1 (P.η ⟨x, hx⟩) (P.η ⟨y, hy⟩)
  have h' : ((untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩ + P.η ⟨y, hy⟩) : NNReal) : ℝ) ≤
      ((max (untiltFieldNorm V P.ξ (P.η ⟨x, hx⟩)) (untiltFieldNorm V P.ξ (P.η ⟨y, hy⟩)) : NNReal) : ℝ) := by
    exact_mod_cast h
  simpa using h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K t) : P.seminorm 0 = 0 := by
  unfold UntiltPoint.seminorm
  rw [dif_pos P.R.zero_mem]
  have : (⟨0, P.R.zero_mem⟩ : P.R) = 0 := rfl
  rw [this, map_zero, ((hCy P.ξ P.dist).2.2.2.2.1 0).2 rfl]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K t) : P.seminorm 1 = 1 := by
  have hd := (hCy P.ξ P.dist).2.1
  have h1 : P.seminorm 1 = P.seminorm 1 * P.seminorm 1 := by rw [← seminorm_mul hCy P P.R.one_mem P.R.one_mem, one_mul]
  have h0 : P.seminorm 1 ≠ 0 := by
    unfold UntiltPoint.seminorm
    rw [dif_pos P.R.one_mem]
    have : (⟨1, P.R.one_mem⟩ : P.R) = 1 := rfl
    rw [this, map_one]
    intro h
    have h2 : untiltFieldNorm V P.ξ 1 = 0 := by exact_mod_cast h
    exact one_ne_zero (((hCy P.ξ P.dist).2.2.2.2.1 1).1 h2)
  have := mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm).symm
  linarith [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_pow (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K t) {x : K} (hx : x ∈ P.R) (n : ℕ) :
    P.seminorm (x ^ n) = P.seminorm x ^ n := by
  induction n with
  | zero => simp [seminorm_one hCy P]
  | succ n ih => rw [pow_succ, seminorm_mul hCy P (P.R.pow_mem hx n) hx, ih, pow_succ]

end
end MoveSeminorm

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.boundaryNormPowLeIdealNorm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BoundaryNormPowLeIdealNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t hCy F₀ l X' N J _ hJ hpow P hP
  obtain ⟨-, -, ⟨R0, hR0, hc0⟩, -⟩ := hP
  have hX0 := F₀.var
  have hX := X'.F.var
  set s := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X (pullToExtension F₀.X J) P with hs
  have hbdd : BddAbove {r | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ pullToExtension F₀.X J R, r = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro r' ⟨R, -, hc, f, hf, rfl⟩
    exact (hc.2 f (pullToExtension_subset hX0 hJ R hf)).1
  have hmemJ : ∀ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ f ∈ pullToExtension F₀.X J R, P.seminorm f ≤ s :=
    fun R hR hc f hf => le_csSup hbdd ⟨R, hR, hc, f, hf, rfl⟩
  have hs0 : 0 ≤ s := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.untiltIdealNorm_nonneg _ _ _
  have hgen : ∀ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ (RB : Subalgebra k K), RB ∈ F₀.X → Dominates (comapBase R) RB →
      ∀ g ∈ F₀.π RB, P.seminorm (algebraMap K K' g) ^ (N - 1) ≤ s := by
    intro R hR hc RB hRB hd g hg
    have hgR : algebraMap K K' g ∈ R := by
      have : g ∈ comapBase R := hd.1 (subset_of_isCoherentIdeal hX0 F₀.idl hRB hg)
      simpa [comapBase] using this
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_pow hCy P (hc.1 hgR), ← map_pow]
    apply hmemJ R hR hc
    apply Submodule.subset_span
    refine ⟨g ^ (N - 1), ⟨RB, hRB, hd, hpow RB hRB ?_⟩, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hg) _
  rcases Nat.eq_zero_or_pos (N - 1) with h0 | hpos
  · rw [h0, pow_zero]
    obtain ⟨A, hA, hRA, hAX⟩ := exists_isNormalAffineChart_of_mem hX hR0
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hπS⟩ := X'.F.idl A hA hAX
    have hfπ : f ∈ X'.F.π R0 := by rw [hπS R0 hRA]; exact Submodule.subset_span hfS
    rw [X'.piEq R0 hR0] at hfπ
    have hex : ∃ RB ∈ F₀.X, Dominates (comapBase R0) RB := by
      by_contra hne
      push Not at hne
      have hemp : (algebraMap K K') '' {g | ∃ R ∈ F₀.X, Dominates (comapBase R0) R ∧ g ∈ F₀.π R} = ∅ := by
        apply Set.image_eq_empty.2
        ext g; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, hd, -⟩; exact hne R hR hd
      have : f ∈ (Submodule.span R0 (∅ : Set K') : Set K') := by
        have hfπ' := hfπ; unfold pullToExtension spanIn at hfπ'; rw [hemp] at hfπ'; exact hfπ'
      rw [Submodule.span_empty] at this
      exact hf0 ((Submodule.mem_bot _).1 this)
    obtain ⟨RB, hRB, hd⟩ := hex
    have h1 : (1 : K) ∈ J RB := by
      apply hpow RB hRB
      rw [h0]
      show (1 : K) ∈ (((Submodule.span RB (F₀.π RB)) ^ 0 : Submodule RB K) : Set K)
      rw [pow_zero]
      exact Submodule.mem_one.2 ⟨1, map_one _⟩
    have := hmemJ R0 hR0 hc0 1 (Submodule.subset_span ⟨1, ⟨RB, hRB, hd, h1⟩, map_one _⟩)
    rwa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_one hCy P] at this
  · have hkey : ∀ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ f ∈ X'.F.π R, P.seminorm f ^ (N - 1) ≤ s := by
      intro R hR hc f hf
      rw [X'.piEq R hR] at hf
      have hfR := pullToExtension_subset hX0 F₀.idl R
      unfold pullToExtension spanIn at hf hfR
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, ⟨RB, hRB, hd, hg⟩, rfl⟩ := hx
        exact hgen R hR hc RB hRB hd g hg
      | zero => rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero hCy P, zero_pow hpos.ne']; exact hs0
      | add x y hx hy ihx ihy =>
        have hxR := hc.1 (hfR hx)
        have hyR := hc.1 (hfR hy)
        calc P.seminorm (x + y) ^ (N - 1) ≤ (max (P.seminorm x) (P.seminorm y)) ^ (N - 1) :=
              pow_le_pow_left₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_add_le_max hCy P hxR hyR) _
          _ ≤ s := by
              rcases le_total (P.seminorm x) (P.seminorm y) with h | h
              · rw [max_eq_right h]; exact ihy
              · rw [max_eq_left h]; exact ihx
      | smul a x hx ihx =>
        rw [Subalgebra.smul_def, smul_eq_mul]
        have hxR := hc.1 (hfR hx)
        have ha1 : P.seminorm (a : K') ≤ 1 := (hc.2 a a.2).1
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_mul hCy P (hc.1 a.2) hxR]
        calc (P.seminorm (a : K') * P.seminorm x) ^ (N - 1) ≤ P.seminorm x ^ (N - 1) :=
              pow_le_pow_left₀ (mul_nonneg (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _))
                (mul_le_of_le_one_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P _) ha1) _
          _ ≤ s := ihx
    set T := {r | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ X'.F.π R, r = P.seminorm f} with hT
    have hTu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P = sSup T := rfl
    have h0T : (0 : ℝ) ∈ T := ⟨R0, hR0, hc0, 0, by
      rw [X'.piEq R0 hR0]; exact Submodule.zero_mem _, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_zero hCy P).symm⟩
    have hTb : BddAbove T := ⟨1, by
      rintro r' ⟨R, hR, hc, f, hf, rfl⟩
      exact (hc.2 f (subset_of_isCoherentIdeal hX X'.F.idl hR hf)).1⟩
    have hT0 : 0 ≤ sSup T := le_csSup hTb h0T
    let φ : ℝ → ℝ := fun x => (max x 0) ^ (N - 1)
    have hφm : Monotone φ := fun a b h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _
    have hφc : ContinuousAt φ (sSup T) := ((continuous_id.max continuous_const).pow _).continuousAt
    have heq := hφm.map_csSup_of_continuousAt hφc ⟨0, h0T⟩ hTb
    rw [hTu]
    have : sSup T ^ (N - 1) = φ (sSup T) := by simp only [φ, max_eq_left hT0]
    rw [this, heq]
    apply csSup_le (Set.Nonempty.image _ ⟨0, h0T⟩)
    rintro _ ⟨t, ⟨R, hR, hc, f, hf, rfl⟩, rfl⟩
    simp only [φ, max_eq_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm.seminorm_nonneg P f)]
    exact hkey R hR hc f hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.pulledIdealContainingBoundaryPowerStable_of_isAdmissible [IsLocalRing k] (hQ0 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PullToExtensionIsAdmissible k) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveIdealNormLe k) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSymm k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PulledIdealContainingBoundaryPowerStable k :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.pulledIdealContainingBoundaryPowerStable_of_normPowLe k hQ0 hS hM (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.boundaryNormPowLeIdealNorm k)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
