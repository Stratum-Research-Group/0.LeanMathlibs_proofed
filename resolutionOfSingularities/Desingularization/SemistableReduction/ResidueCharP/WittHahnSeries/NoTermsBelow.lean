import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

namespace SeriesFiltration

structure LevelCompatibility : Prop where
  add : CoeffAddOfCoeffZeroBelow.{u}
  mul : CoeffMulOfCoeffZeroBelow.{u}
  fd : CoeffSubOfCoeffEqBelow.{u}
  eqBelowOfSubZero : CoeffEqBelowOfCoeffSubZeroBelow.{u}
  c01 : ZeroAndOneEqSingle.{u}

def NoTermsBelow {p : ℕ} {e : ℝ} {R : Type u} [Zero R] (x : TeichmullerSeries p e R) (g : ℝ) : Prop := ∀ h < g, x.coeff h = 0

theorem NoTermsBelow.mono {p : ℕ} {e : ℝ} {R : Type u} [Zero R] {x : TeichmullerSeries p e R} {g g' : ℝ} (h : NoTermsBelow x g) (hg : g' ≤ g) : NoTermsBelow x g' :=
  fun a ha => h a (lt_of_lt_of_le ha hg)

theorem exists_pos_noTermsBelow_of_hasPosSupport {p : ℕ} {e : ℝ} {R : Type u} [Zero R] {x : TeichmullerSeries p e R} (hx : HasPosSupport x) : ∃ δ : ℝ, 0 < δ ∧ NoTermsBelow x δ := by
  by_cases hne : x.support.Nonempty
  · refine ⟨x.isWF_support.min hne, ?_, fun h hh => ?_⟩
    · by_contra hcon
      exact (x.isWF_support.min_mem hne) (hx _ (not_lt.1 hcon))
    · by_contra hcon
      exact x.isWF_support.not_lt_min hne hcon hh
  · refine ⟨1, one_pos, fun h _ => ?_⟩
    by_contra hcon
    exact hne ⟨h, hcon⟩

theorem NoTermsBelow.hasPosSupport {p : ℕ} {e : ℝ} {R : Type u} [Zero R] {x : TeichmullerSeries p e R} {δ : ℝ} (h : NoTermsBelow x δ) (hδ : 0 < δ) : HasPosSupport x :=
  fun a ha => h a (lt_of_le_of_lt ha hδ)

section
variable {p : ℕ} [Fact p.Prime] {e : ℝ} {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R]

theorem zero_coeff (H : LevelCompatibility.{u}) (he : 0 < e) (g : ℝ) : (0 : TeichmullerSeries p e R).coeff g = 0 := by
  rw [(H.c01 p e he R).1]; rfl

theorem noTermsBelow_zero (H : LevelCompatibility.{u}) (he : 0 < e) (g : ℝ) : NoTermsBelow (0 : TeichmullerSeries p e R) g := fun h _ => zero_coeff H he h

theorem noTermsBelow_single (g : ℝ) (a : R) : NoTermsBelow (single g a : TeichmullerSeries p e R) g := fun _ hh => coeff_single_of_ne (ne_of_lt hh) a

theorem noTermsBelow_one (H : LevelCompatibility.{u}) (he : 0 < e) : NoTermsBelow (1 : TeichmullerSeries p e R) 0 := by
  rw [(H.c01 p e he R).2]; exact noTermsBelow_single 0 1

theorem coeff_one_zero (H : LevelCompatibility.{u}) (he : 0 < e) : (1 : TeichmullerSeries p e R).coeff 0 = 1 := by
  rw [(H.c01 p e he R).2]; exact coeff_single_same 0 1

theorem noTermsBelow_add (H : LevelCompatibility.{u}) (he : 0 < e) {x y : TeichmullerSeries p e R} {g : ℝ} (hx : NoTermsBelow x g) (hy : NoTermsBelow y g) : NoTermsBelow (x + y) g :=
  (H.add p e he R x y g hx hy).1

theorem noTermsBelow_mul (H : LevelCompatibility.{u}) (he : 0 < e) {x y : TeichmullerSeries p e R} {g g' : ℝ} (hx : NoTermsBelow x g) (hy : NoTermsBelow y g') : NoTermsBelow (x * y) (g + g') :=
  (H.mul p e he R x y g g' hx hy).1

theorem noTermsBelow_neg (H : LevelCompatibility.{u}) (he : 0 < e) {x : TeichmullerSeries p e R} {g : ℝ} (hx : NoTermsBelow x g) : NoTermsBelow (-x) g := by
  have h := (H.fd p e he R 0 x g fun h hh => by rw [zero_coeff H he, hx h hh]).1
  rwa [zero_sub] at h

theorem eq_zero_of_forall_noTermsBelow (H : LevelCompatibility.{u}) (he : 0 < e) {x : TeichmullerSeries p e R} (hx : ∀ g, NoTermsBelow x g) : x = 0 := by
  apply ext
  intro g
  rw [zero_coeff H he]
  exact hx (g + 1) g (by linarith)

def nonnegSupportSubring (H : LevelCompatibility.{u}) (he : 0 < e) : Subring (TeichmullerSeries p e R) where
  carrier := {x | NoTermsBelow x 0}
  mul_mem' := fun {x y} hx hy => by
    have h := noTermsBelow_mul H he hx hy
    rwa [add_zero] at h
  one_mem' := noTermsBelow_one H he
  add_mem' := fun hx hy => noTermsBelow_add H he hx hy
  zero_mem' := noTermsBelow_zero H he 0
  neg_mem' := fun hx => noTermsBelow_neg H he hx

theorem noTermsBelow_zero_of_eq_one_add_mul (H : LevelCompatibility.{u}) (he : 0 < e) {y ζ : TeichmullerSeries p e R} (hζ : HasPosSupport ζ) (hy : y = 1 + ζ * y) : NoTermsBelow y 0 := by
  obtain ⟨δ, hδ, hl⟩ := exists_pos_noTermsBelow_of_hasPosSupport hζ
  by_contra hcon
  have hne : y.support.Nonempty := by
    by_contra hne
    exact hcon fun h _ => by
      by_contra h2
      exact hne ⟨h, h2⟩
  set g := y.isWF_support.min hne with hg
  have hyg : NoTermsBelow y g := fun h hh => by
    by_contra h2
    exact y.isWF_support.not_lt_min hne h2 hh
  have hg0 : g < 0 := by
    by_contra h3
    exact hcon (hyg.mono (not_lt.1 h3))
  have h1 : NoTermsBelow (1 + ζ * y) (min 0 (δ + g)) :=
    noTermsBelow_add H he ((noTermsBelow_one H he).mono (min_le_left _ _)) ((noTermsBelow_mul H he hl hyg).mono (min_le_right _ _))
  rw [← hy] at h1
  exact (y.isWF_support.min_mem hne) (h1 g (lt_min hg0 (by linarith)))

theorem exists_inv_one_sub_of_hasPosSupport (H : LevelCompatibility.{u}) (he : 0 < e) {ζ : TeichmullerSeries p e R} (hζ : HasPosSupport ζ) : ∃ y : TeichmullerSeries p e R, NoTermsBelow y 0 ∧ (1 - ζ) * y = 1 := by
  obtain ⟨δ, hδ, hl⟩ := exists_pos_noTermsBelow_of_hasPosSupport hζ
  have hpos : 0 < (teichmullerSeries ζ).orderTop := by
    have h1 : ((δ : ℝ) : WithTop ℝ) ≤ (teichmullerSeries ζ).orderTop := by
      rw [HahnSeries.le_orderTop_iff_forall]
      intro j hj
      change WittVector.teichmuller p (ζ.coeff j) = 0
      rw [hl j (by exact_mod_cast hj), WittVector.teichmuller_zero]
    exact lt_of_lt_of_le (by exact_mod_cast hδ) h1
  have h2 := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers hpos
  have h3 := congrArg (RingModel.red : WittHahnSeries p R →+* TeichmullerSeries p e R) h2
  rw [map_mul, map_sub, map_one, RingModel.red_teichmullerSeries] at h3
  refine ⟨_, noTermsBelow_zero_of_eq_one_add_mul H he hζ ?_, h3⟩
  linear_combination h3

end

end SeriesFiltration

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SeriesFiltration

theorem isUnitIffCoeffZeroIsUnit_of_coeffAddMul (hA : CoeffAddOfCoeffZeroBelow.{u}) (hM : CoeffMulOfCoeffZeroBelow.{u}) (hF : CoeffSubOfCoeffEqBelow.{u}) (hF' : CoeffEqBelowOfCoeffSubZeroBelow.{u}) (h01 : ZeroAndOneEqSingle.{u}) : IsUnitIffCoeffZeroIsUnit.{u} := by
  have H : LevelCompatibility.{u} := ⟨hA, hM, hF, hF', h01⟩
  intro p _ e he R _ _ _ _ x hx
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h1 := (hM p e he R x y 0 0 hx hy).2
    rw [add_zero, hxy, coeff_one_zero H he] at h1
    exact IsUnit.of_mul_eq_one _ h1.symm
  · rintro ⟨u, hu⟩
    have h1 := hM p e he R (single 0 ((u⁻¹ : Rˣ) : R)) x 0 0 (noTermsBelow_single 0 _) hx
    rw [add_zero, coeff_single_same, ← hu, Units.inv_mul] at h1
    have h2 := hF p e he R 1 (single 0 ((u⁻¹ : Rˣ) : R) * x) 0 fun h hh => by rw [noTermsBelow_one H he h hh, h1.1 h hh]
    rw [coeff_one_zero H he, h1.2, sub_self] at h2
    have hζ : HasPosSupport (1 - single 0 ((u⁻¹ : Rˣ) : R) * x) := fun h hh => by
      rcases lt_or_eq_of_le hh with h3 | h3
      · exact h2.1 h h3
      · rw [h3]; exact h2.2
    obtain ⟨y, hy, hy1⟩ := exists_inv_one_sub_of_hasPosSupport H he hζ
    refine ⟨single 0 ((u⁻¹ : Rˣ) : R) * y, ?_, ?_⟩
    · have h4 := noTermsBelow_mul H he (noTermsBelow_single (p := p) (e := e) 0 ((u⁻¹ : Rˣ) : R)) hy
      rwa [add_zero] at h4
    · linear_combination hy1

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
