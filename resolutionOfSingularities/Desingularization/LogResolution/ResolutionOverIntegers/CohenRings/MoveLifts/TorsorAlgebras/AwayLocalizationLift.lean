import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductDoubleChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside 

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.le_of_eq_away {A R : Subalgebra Λ K} {g : K} (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) : A ≤ R := hR ▸ le_adjoinInverse A g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.isLocalization_away {A R : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) :
    letI := (Subalgebra.inclusion (le_of_eq_away hR)).toRingHom.toAlgebra
    IsLocalization.Away g R := by
  letI := (Subalgebra.inclusion (le_of_eq_away hR)).toRingHom.toAlgebra
  have hinv : (g : K)⁻¹ ∈ R := hR ▸ inv_mem_adjoinInverse A g
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(g : K)⁻¹ ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
    show (g : K) ^ n * (g : K)⁻¹ ^ n = 1
    rw [← mul_pow, mul_inv_cancel₀ hg, one_pow]
  · rintro ⟨z, hz⟩
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoinInverse g.2 hg (hR ▸ hz)
    exact ⟨(⟨(g : K) ^ n * z, hn⟩, ⟨g ^ n, n, rfl⟩), Subtype.ext (by
      show z * (g : K) ^ n = (g : K) ^ n * z
      ring)⟩
  · intro x y h
    refine ⟨1, ?_⟩
    have : x = y := Subtype.ext (show (x : K) = y from congrArg (fun t : R => (t : K)) h)
    rw [this]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.liftAdjoinInverse {A R : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) {T : Type u}
    [CommRing T] (f : A →+* T) (hf : IsUnit (f g)) : R →+* T :=
  letI := (Subalgebra.inclusion (le_of_eq_away hR)).toRingHom.toAlgebra
  haveI := isLocalization_away hg hR
  IsLocalization.Away.lift g hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.awayLift_inclusion {A R : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) {T : Type u}
    [CommRing T] (f : A →+* T) (hf : IsUnit (f g)) (a : A) :
    liftAdjoinInverse hg hR f hf ⟨a, le_of_eq_away hR a.2⟩ = f a := by
  letI := (Subalgebra.inclusion (le_of_eq_away hR)).toRingHom.toAlgebra
  haveI := isLocalization_away hg hR
  exact IsLocalization.Away.lift_eq g hf a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.awayLift_mul_pow {A R : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) {T : Type u}
    [CommRing T] (f : A →+* T) (hf : IsUnit (f g)) (x : R) (m : ℕ) (a : A) (h : (x : K) * (g : K) ^ m = a) :
    liftAdjoinInverse hg hR f hf x * f g ^ m = f a := by
  have e : x * (⟨g, le_of_eq_away hR g.2⟩ : R) ^ m = ⟨a, le_of_eq_away hR a.2⟩ := Subtype.ext (by push_cast; exact h)
  rw [← awayLift_inclusion hg hR f hf, ← awayLift_inclusion hg hR f hf a, ← map_pow, ← map_mul, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.exists_pow_mul_eq_of_away {A R : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) (hR : R = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g) (x : R) :
    ∃ (m : ℕ) (a : A), (x : K) * (g : K) ^ m = a := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoinInverse g.2 hg (show (x : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g by rw [← hR]; exact x.2)
  exact ⟨n, ⟨_, hn⟩, by simp only; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.exists_mul_eq_of_forall_localizationAt {A : Subalgebra Λ K} {g : A} (hg : (g : K) ≠ 0) {y w : K}
    (h : ∀ P : Ideal A, P.IsPrime → g ∉ P → ∃ c ∈ localizationAt A P, y = c * w) :
    ∃ c ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A g, y = c * w := by
  let I : Ideal A :=
    { carrier := {a | ∃ c : A, (a : K) * y = c * w}
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by push_cast; rw [add_mul, add_mul, hc, hd]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ⟨c, hc⟩
        refine ⟨r * c, ?_⟩
        simp only [smul_eq_mul]
        push_cast
        rw [mul_assoc, hc, mul_assoc] }
  by_cases hrad : g ∈ I.radical
  · obtain ⟨n, c, hc⟩ := hrad
    refine ⟨c * (g : K)⁻¹ ^ n, mul_mem (le_adjoinInverse A _ c.2) (pow_mem (inv_mem_adjoinInverse A _) n), ?_⟩
    have e : (g : K) ^ n * y = c * w := by simpa using hc
    have hgn : (g : K) ^ n ≠ 0 := pow_ne_zero _ hg
    rw [inv_pow, mul_right_comm, ← e]
    field_simp
  · simp only [Ideal.radical_eq_sInf, Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall, exists_prop] at hrad
    obtain ⟨P, ⟨hIP, hP⟩, hgP⟩ := hrad
    obtain ⟨c, hc, rfl⟩ := h P hP hgP
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hP).1 hc
    have hbI : b ∈ I := ⟨a, by field_simp [coe_ne_zero_of_not_mem hb]⟩
    exact (hb (hIP hbI)).elim

end

section
variable {Λ K K₀ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₀] [Algebra Λ K₀]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.exists_mem_spec_dominated_by_localizationAt (A₀ : Subalgebra Λ K₀) (ι : K₀ →ₐ[Λ] K) {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime)
    (hι : ∀ a ∈ A₀, ι a ∈ localizationAt A P) :
    ∃ R₀ ∈ spec A₀, (∀ x ∈ R₀, ι x ∈ localizationAt A P) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn (localizationAt A P) := by
  have frac : ∀ a : A₀, ∃ e f : A, f ∉ P ∧ ι a * f = e := fun a => by
    obtain ⟨e, f, hf, h⟩ := (mem_localizationAt_iff hP).1 (hι a a.2)
    exact ⟨e, f, hf, by rw [h, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hf)]⟩
  let Q : Ideal A₀ :=
    { carrier := {a | ∃ c d : A, c ∈ P ∧ d ∉ P ∧ ι a * d = c}
      add_mem' := by
        rintro a b ⟨c, d, hc, hd, e⟩ ⟨c', d', hc', hd', e'⟩
        refine ⟨c * d' + c' * d, d * d', P.add_mem (P.mul_mem_right _ hc) (P.mul_mem_right _ hc'),
          fun h => (hP.mem_or_mem h).elim hd hd', ?_⟩
        push_cast
        rw [map_add]
        linear_combination (d' : K) * e + (d : K) * e'
      zero_mem' := ⟨0, 1, P.zero_mem, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩
      smul_mem' := by
        rintro r a ⟨c, d, hc, hd, e⟩
        obtain ⟨e₁, f₁, hf₁, e₂⟩ := frac r
        refine ⟨e₁ * c, d * f₁, P.mul_mem_left _ hc, fun h => (hP.mem_or_mem h).elim hd hf₁, ?_⟩
        simp only [smul_eq_mul]
        push_cast
        rw [map_mul]
        linear_combination (ι (a : K₀) * d) * e₂ + (e₁ : K) * e }
  have hQ : Q.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one Q).2 ?_, ?_⟩
    · rintro ⟨c, d, hc, hd, e⟩
      apply hd
      have : d = c := Subtype.ext (by simpa using e)
      rw [this]; exact hc
    · rintro a b ⟨c, d, hc, hd, e⟩
      obtain ⟨e₁, f₁, hf₁, h₁⟩ := frac a
      obtain ⟨e₂, f₂, hf₂, h₂⟩ := frac b
      have key : e₁ * e₂ * d = c * (f₁ * f₂) := Subtype.ext (by
        push_cast
        rw [← h₁, ← h₂, ← e]
        push_cast
        rw [map_mul]
        ring)
      have hmem : e₁ * e₂ * d ∈ P := key ▸ P.mul_mem_right _ hc
      rcases hP.mem_or_mem hmem with h | h
      · rcases hP.mem_or_mem h with h | h
        · exact Or.inl ⟨e₁, f₁, h, hf₁, h₁⟩
        · exact Or.inr ⟨e₂, f₂, h, hf₂, h₂⟩
      · exact (hd h).elim
  have unit : ∀ b : A₀, b ∉ Q → ∃ e f : A, e ∉ P ∧ f ∉ P ∧ ι b * f = e := fun b hb => by
    obtain ⟨e, f, hf, h⟩ := frac b
    exact ⟨e, f, fun he => hb ⟨e, f, he, hf, h⟩, hf, h⟩
  have dom : ∀ x ∈ localizationAt A₀ Q, ι x ∈ localizationAt A P := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hQ).1 hx
    obtain ⟨e, f, he, hf, h⟩ := unit b hb
    have hb' : ι (b : K₀) = e / f := by rw [← h, mul_div_cancel_right₀ _ (coe_ne_zero_of_not_mem hf)]
    rw [map_div₀, hb', div_div_eq_mul_div, div_eq_mul_inv]
    exact mul_mem (mul_mem (hι a a.2) (le_localizationAt A P f.2)) (inv_mem_localizationAt he)
  refine ⟨localizationAt A₀ Q, ⟨Q, hQ, rfl⟩, dom, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨dom x hx, ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hQ).1 hx
  have ha : a ∈ Q := by
    by_contra ha
    apply hnu
    refine ⟨hx, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem (le_localizationAt A₀ Q b.2) (inv_mem_localizationAt ha)
  obtain ⟨c, d, hc, hd, e⟩ := ha
  obtain ⟨e₁, f₁, he₁, hf₁, h₁⟩ := unit b hb
  rintro ⟨-, hne, hinv⟩
  obtain ⟨u, v, hv, huv⟩ := (mem_localizationAt_iff hP).1 hinv
  have hd0 := coe_ne_zero_of_not_mem hd; have he0 := coe_ne_zero_of_not_mem he₁; have hf0 := coe_ne_zero_of_not_mem hf₁; have hv0 := coe_ne_zero_of_not_mem hv
  have hia : ι (a : K₀) = c / d := by rw [← e, mul_div_cancel_right₀ _ hd0]
  have hib : ι (b : K₀) = e₁ / f₁ := by rw [← h₁, mul_div_cancel_right₀ _ hf0]
  have h1 : ι ((a : K₀) / b) * (u / v) = 1 := by rw [← huv, mul_inv_cancel₀ hne]
  rw [map_div₀, hia, hib] at h1
  have key : d * e₁ * v = c * f₁ * u := Subtype.ext (by
    push_cast
    field_simp at h1
    linear_combination -h1)
  have hmem : d * e₁ * v ∈ P := key ▸ P.mul_mem_right _ (P.mul_mem_right _ hc)
  rcases hP.mem_or_mem hmem with h | h
  · rcases hP.mem_or_mem h with h | h
    · exact hd h
    · exact he₁ h
  · exact hv h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart
