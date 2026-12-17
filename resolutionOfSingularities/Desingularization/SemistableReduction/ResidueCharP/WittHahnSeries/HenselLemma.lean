import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PrimeNormAndPerfection
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.NoTermsBelow
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.HenselFiltration

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

namespace SeriesFiltration

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]

def levelIdeal (H : LevelCompatibility.{u}) (he : 0 < e) (g : ℝ) : Ideal (nonnegSupportSubring (p := p) (R := R) H he) where
  carrier := {z | NoTermsBelow (z : TeichmullerSeries p e R) g}
  add_mem' := fun hx hy => noTermsBelow_add H he hx hy
  zero_mem' := noTermsBelow_zero H he g
  smul_mem' := fun c x hx => by
    have h := noTermsBelow_mul H he c.2 hx
    rwa [zero_add] at h

theorem exists_limit_of_cauchy_levelIdeal (H : LevelCompatibility.{u}) (he : 0 < e) (x : ℕ → nonnegSupportSubring (p := p) (R := R) H he)
    (hx : ∀ g, ∃ N, ∀ m ≥ N, ∀ n ≥ N, x m - x n ∈ levelIdeal H he g) : ∃ y, ∀ g, ∃ N, ∀ n ≥ N, y - x n ∈ levelIdeal H he g := by
  obtain ⟨y, hy⟩ := existsLimitOfCoeffStationary p e R (fun n => (x n : TeichmullerSeries p e R)) (fun g => by
    obtain ⟨N, hN⟩ := hx g
    exact ⟨N, fun m hm n hn => H.eqBelowOfSubZero p e he R _ _ g (hN m hm n hn)⟩)
  have hy0 : NoTermsBelow y 0 := fun h hh => by
    obtain ⟨N, hN⟩ := hy 0
    rw [hN N le_rfl h hh]
    exact (x N).2 h hh
  refine ⟨⟨y, hy0⟩, fun g => ?_⟩
  obtain ⟨N, hN⟩ := hy g
  exact ⟨N, fun n hn => (H.fd p e he R y (x n) g (hN n hn)).1⟩

theorem eval_map_subtype (H : LevelCompatibility.{u}) (he : 0 < e) (q : Polynomial (nonnegSupportSubring (p := p) (R := R) H he)) (z : nonnegSupportSubring (p := p) (R := R) H he) :
    (q.map (nonnegSupportSubring (p := p) (R := R) H he).subtype).eval (z : TeichmullerSeries p e R) = ((q.eval z : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (nonnegSupportSubring (p := p) (R := R) H he).subtype z

theorem existsUnique_eval_eq_zero_of_isUnit_coeff_zero (H : LevelCompatibility.{u}) (hU : IsUnitIffCoeffZeroIsUnit.{u}) (he : 0 < e) (f : Polynomial (nonnegSupportSubring (p := p) (R := R) H he)) (b₀ : nonnegSupportSubring (p := p) (R := R) H he)
    (hu : IsUnit (((f.derivative.eval b₀ : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R).coeff 0))
    (h0 : HasPosSupport ((f.eval b₀ : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R)) :
    (∃ b, HasPosSupport ((b - b₀ : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) ∧ f.eval b = 0) ∧
    ∀ b b' : nonnegSupportSubring (p := p) (R := R) H he, HasPosSupport ((b - b₀ : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) →
      HasPosSupport ((b' - b₀ : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) → f.eval b = 0 → f.eval b' = 0 → b' = b := by
  constructor
  · obtain ⟨δ, hδ, hl⟩ := exists_pos_noTermsBelow_of_hasPosSupport h0
    obtain ⟨y, hy, hy1⟩ := (hU p e he R _ (f.derivative.eval b₀).2).2 hu
    obtain ⟨b, hb, hb0⟩ := exists_eval_eq_zero_of_complete_filtration (levelIdeal H he) (fun g g' hg z hz => NoTermsBelow.mono hz hg)
      (fun g g' x y hx hy => noTermsBelow_mul H he hx hy) (fun x hx => Subtype.ext (eq_zero_of_forall_noTermsBelow H he hx)) (exists_limit_of_cauchy_levelIdeal H he)
      f b₀ ⟨y, hy⟩ δ hδ (Subtype.ext hy1) hl
    exact ⟨b, NoTermsBelow.hasPosSupport hb hδ, hb0⟩
  · intro b b' hb hb' hfb hfb'
    obtain ⟨δ₁, hδ₁, hl₁⟩ := exists_pos_noTermsBelow_of_hasPosSupport hb
    obtain ⟨δ₂, hδ₂, hl₂⟩ := exists_pos_noTermsBelow_of_hasPosSupport hb'
    have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have m1 : b - b₀ ∈ levelIdeal H he (min δ₁ δ₂) := NoTermsBelow.mono hl₁ (min_le_left _ _)
    have m2 : b' - b₀ ∈ levelIdeal H he (min δ₁ δ₂) := NoTermsBelow.mono hl₂ (min_le_right _ _)
    obtain ⟨k, hk⟩ := f.binomExpansion b (b' - b)
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b b₀ f.derivative
    rw [add_sub_cancel, hfb, hfb'] at hk
    have m3 : (f.derivative.eval b + k * (b' - b)) - f.derivative.eval b₀ ∈ levelIdeal H he (min δ₁ δ₂) := by
      have : (f.derivative.eval b + k * (b' - b)) - f.derivative.eval b₀ = (b - b₀) * q + k * ((b' - b₀) - (b - b₀)) := by
        linear_combination hq
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ m1) (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ m2 m1))
    have h1 := H.eqBelowOfSubZero p e he R _ _ _ m3 0 hδ
    obtain ⟨y, hy, hy1⟩ := (hU p e he R _ (f.derivative.eval b + k * (b' - b)).2).2 (by rw [h1]; exact hu)
    have hy2 : (f.derivative.eval b + k * (b' - b)) * (⟨y, hy⟩ : nonnegSupportSubring (p := p) (R := R) H he) = 1 := Subtype.ext hy1
    have : b' - b = 0 := by
      linear_combination (-(b' - b)) * hy2 - (⟨y, hy⟩ : nonnegSupportSubring (p := p) (R := R) H he) * hk
    exact sub_eq_zero.1 this

end

end SeriesFiltration

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesFiltration

theorem existsUniqueRootHensel_of_coeffAddMul (hA : CoeffAddOfCoeffZeroBelow.{u}) (hM : CoeffMulOfCoeffZeroBelow.{u}) (hF : CoeffSubOfCoeffEqBelow.{u}) (hF' : CoeffEqBelowOfCoeffSubZeroBelow.{u}) (h01 : ZeroAndOneEqSingle.{u}) : ExistsUniqueRootHensel.{u} := by
  have H : LevelCompatibility.{u} := ⟨hA, hM, hF, hF', h01⟩
  have hU := isUnitIffCoeffZeroIsUnit_of_coeffAddMul hA hM hF hF' h01
  intro p _ e he R _ _ _ _ f b₀ hf hb₀ hunit hpos
  have hp : (↑f.coeffs : Set (TeichmullerSeries p e R)) ⊆ (nonnegSupportSubring (p := p) (R := R) H he) := fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact hf n
  have hmap : (f.toSubring (nonnegSupportSubring (p := p) (R := R) H he) hp).map (nonnegSupportSubring (p := p) (R := R) H he).subtype = f := Polynomial.map_toSubring f _ hp
  set F := f.toSubring (nonnegSupportSubring (p := p) (R := R) H he) hp with hFdef
  have ev : ∀ z : nonnegSupportSubring (p := p) (R := R) H he, f.eval (z : TeichmullerSeries p e R) = ((F.eval z : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) := fun z => by
    rw [← eval_map_subtype, hmap]
  have evd : ∀ z : nonnegSupportSubring (p := p) (R := R) H he, f.derivative.eval (z : TeichmullerSeries p e R) = ((F.derivative.eval z : nonnegSupportSubring (p := p) (R := R) H he) : TeichmullerSeries p e R) := fun z => by
    rw [← eval_map_subtype, ← Polynomial.derivative_map, hmap]
  obtain ⟨⟨b, hb, hb0⟩, huniq⟩ := existsUnique_eval_eq_zero_of_isUnit_coeff_zero H hU he F ⟨b₀, hb₀⟩ (by rw [← evd]; exact hunit) (by rw [← ev]; exact hpos)
  refine ⟨(b : TeichmullerSeries p e R), ⟨b.2, hb, by rw [ev, hb0]; rfl⟩, ?_⟩
  rintro b' ⟨h1, h2, h3⟩
  have h4 := huniq b ⟨b', h1⟩ hb h2 hb0 (Subtype.ext (by rw [← ev]; exact h3))
  exact congrArg Subtype.val h4

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
