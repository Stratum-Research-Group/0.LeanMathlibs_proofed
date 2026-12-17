import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PartialCohenSubringIntegralExtension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Polynomial.Basic
open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

attribute [local instance] ZMod.algebra

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] (B : Set κ)

noncomputable def evalAtBasis : MvPolynomial B ℤ →+* κ := eval₂Hom (Int.castRingHom κ) (fun b : B => (b : κ))

theorem evalAtBasis_X (b : B) : evalAtBasis B (X b) = b := eval₂Hom_X' _ _ _

variable {B}

theorem exists_eq_p_mul_of_evalAtBasis_eq_zero (hB : AlgebraicIndependent (ZMod p) (fun b : B => (b : κ))) {f : MvPolynomial B ℤ}
    (hf : evalAtBasis B f = 0) : ∃ f', f = C ((p : ℕ) : ℤ) * f' := by
  have h1 : evalAtBasis B f = MvPolynomial.aeval (fun b : B => (b : κ)) (map (Int.castRingHom (ZMod p)) f) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    show eval₂ _ _ f = eval₂ _ _ f
    congr 1
    exact RingHom.ext_int _ _
  rw [h1] at hf
  have h2 : map (Int.castRingHom (ZMod p)) f = 0 := hB (by rw [hf, map_zero])
  have h3 : f ∈ RingHom.ker (map (Int.castRingHom (ZMod p)) : MvPolynomial B ℤ →+* MvPolynomial B (ZMod p)) :=
    RingHom.mem_ker.2 h2
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at h3
  obtain ⟨a, ha⟩ := h3
  exact ⟨a, by rw [← ha, mul_comm]⟩

theorem exists_eq_p_pow_mul_evalAtBasis_ne_zero (hB : AlgebraicIndependent (ZMod p) (fun b : B => (b : κ))) (m : B →₀ ℕ) :
    ∀ N : ℕ, ∀ f : MvPolynomial B ℤ, coeff m f ≠ 0 → (coeff m f).natAbs = N →
      ∃ n : ℕ, ∃ f' : MvPolynomial B ℤ, f = C ((p : ℕ) : ℤ) ^ n * f' ∧ evalAtBasis B f' ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hm hN
  by_cases h : evalAtBasis B f = 0
  · obtain ⟨f', rfl⟩ := exists_eq_p_mul_of_evalAtBasis_eq_zero hB h
    have hm' : coeff m f' ≠ 0 := by intro h0; apply hm; rw [coeff_C_mul, h0, mul_zero]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hlt : (coeff m f').natAbs < N := by
      rw [← hN, coeff_C_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have := Int.natAbs_pos.2 hm'
      nlinarith
    obtain ⟨n, f'', hf'', h''⟩ := ih _ hlt f' hm' rfl
    exact ⟨n + 1, f'', by rw [hf'', pow_succ]; ring, h''⟩
  · exact ⟨0, f, by simp, h⟩

variable {Ω : Type u} [Field Ω] [CharZero Ω] (j : MvPolynomial B ℤ →+* Ω)

noncomputable def polynomialLocalizationCandidate (hB : AlgebraicIndependent (ZMod p) (fun b : B => (b : κ)))
    (hj : Function.Injective j) : PartialCohenSubring p Ω κ B := by
  classical
  have hjg : ∀ {g}, evalAtBasis B g ≠ 0 → j g ≠ 0 := fun {g} hg => by
    rw [map_ne_zero_iff j hj]; rintro rfl; exact hg (map_zero _)
  have hjp : j (C ((p : ℕ) : ℤ)) = (p : Ω) := by
    rw [← RingHom.comp_apply]; exact map_natCast (j.comp C) p
  have hp0 : ((p : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have wd : ∀ f g f' g', evalAtBasis B g ≠ 0 → evalAtBasis B g' ≠ 0 → j f / j g = j f' / j g' →
      evalAtBasis B f / evalAtBasis B g = evalAtBasis B f' / evalAtBasis B g' := by
    intro f g f' g' hg hg' h
    rw [div_eq_div_iff (hjg hg) (hjg hg'), ← map_mul, ← map_mul] at h
    rw [div_eq_div_iff hg hg', ← map_mul, ← map_mul, hj h]
  let P : Ω → Prop := fun x => ∃ fg : MvPolynomial B ℤ × MvPolynomial B ℤ, evalAtBasis B fg.2 ≠ 0 ∧ x = j fg.1 / j fg.2
  let ι : Ω → κ := fun x => if h : P x then evalAtBasis B (Classical.choose h).1 / evalAtBasis B (Classical.choose h).2 else 0
  have hι : ∀ f g, evalAtBasis B g ≠ 0 → ι (j f / j g) = evalAtBasis B f / evalAtBasis B g := by
    intro f g hg
    have h : P (j f / j g) := ⟨(f, g), hg, rfl⟩
    simp only [ι, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    exact wd _ _ _ _ h1 hg h2.symm
  have hP : ∀ f g, evalAtBasis B g ≠ 0 → P (j f / j g) := fun f g hg => ⟨(f, g), hg, rfl⟩
  have hgg : ∀ {g g'}, evalAtBasis B g ≠ 0 → evalAtBasis B g' ≠ 0 → evalAtBasis B (g * g') ≠ 0 := fun hg hg' => by
    rw [map_mul]; exact mul_ne_zero hg hg'
  have hadd : ∀ f g f' g', evalAtBasis B g ≠ 0 → evalAtBasis B g' ≠ 0 →
      j f / j g + j f' / j g' = j (f * g' + g * f') / j (g * g') := by
    intro f g f' g' hg hg'
    rw [div_add_div _ _ (hjg hg) (hjg hg'), map_add, map_mul, map_mul, map_mul]
  have hmul : ∀ f g f' g', j f / j g * (j f' / j g') = j (f * f') / j (g * g') := by
    intro f g f' g'
    rw [div_mul_div_comm, map_mul, map_mul]
  let S : Subring Ω :=
    { carrier := {x | P x}
      mul_mem' := by
        rintro _ _ ⟨⟨f, g⟩, hg, rfl⟩ ⟨⟨f', g'⟩, hg', rfl⟩
        rw [hmul]; exact hP _ _ (hgg hg hg')
      one_mem' := ⟨(1, 1), by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨⟨f, g⟩, hg, rfl⟩ ⟨⟨f', g'⟩, hg', rfl⟩
        rw [hadd f g f' g' hg hg']; exact hP _ _ (hgg hg hg')
      zero_mem' := ⟨(0, 1), by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩
        exact ⟨(-f, g), hg, by simp [neg_div]⟩ }
  exact
    { S := S
      ι := ι
      one := by
        have : (1 : Ω) = j 1 / j 1 := by simp
        rw [this, hι _ _ (by simp)]; simp
      add := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩ _ ⟨⟨f', g'⟩, hg', rfl⟩
        rw [hadd f g f' g' hg hg', hι _ _ (hgg hg hg'), hι _ _ hg, hι _ _ hg', div_add_div _ _ hg hg',
          map_add, map_mul, map_mul, map_mul]
      mul := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩ _ ⟨⟨f', g'⟩, hg', rfl⟩
        rw [hmul, hι _ _ (hgg hg hg'), hι _ _ hg, hι _ _ hg', div_mul_div_comm, map_mul, map_mul]
      inv := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩ h
        rw [hι _ _ hg] at h
        exact ⟨(g, f), left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h), (inv_div _ _)⟩
      divp := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩ h
        rw [hι _ _ hg, div_eq_zero_iff] at h
        obtain ⟨f', rfl⟩ := exists_eq_p_mul_of_evalAtBasis_eq_zero hB (h.resolve_right hg)
        refine ⟨(f', g), hg, ?_⟩
        simp only [map_mul, hjp]
        field_simp
      sep := by
        rintro _ ⟨⟨f, g⟩, hg, rfl⟩ hx
        have hf : f ≠ 0 := by rintro rfl; simp at hx
        obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hf
        obtain ⟨n, f', rfl, hf'⟩ := exists_eq_p_pow_mul_evalAtBasis_ne_zero hB m _ f hm rfl
        have heq : j (C ((p : ℕ) : ℤ) ^ n * f') / j g / (p : Ω) ^ n = j f' / j g := by
          simp only [map_mul, map_pow, hjp]
          field_simp
        refine ⟨n, heq ▸ hP _ _ hg, ?_⟩
        rw [heq, hι _ _ hg]
        exact div_ne_zero hf' hg
      base := by
        intro b hb
        refine ⟨j (X ⟨b, hb⟩) / j 1, hP _ _ (by simp), ?_⟩
        rw [hι _ _ (by simp), evalAtBasis_X, map_one, div_one] }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing
