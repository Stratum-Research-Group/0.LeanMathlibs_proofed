import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueIndependence
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

section
variable {Λ : Type u} [Field Λ] (κ : Subfield Λ) {e : ℕ} (σ : Fin e → Λ)

def MvPolyIndependent {f : ℕ} (b : Fin f → Λ) : Prop :=
  ∀ P : Fin f → MvPolynomial (Fin e) κ, ∑ i, MvPolynomial.aeval σ (P i) * b i = 0 → ∀ i, P i = 0

theorem aeval_eq_sum_support_coeff_mul_prod (P : MvPolynomial (Fin e) κ) :
    MvPolynomial.aeval σ P = ∑ I ∈ P.support, ((P.coeff I : κ) : Λ) * I.prod fun k d => σ k ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.aeval_monomial]; rfl

theorem exists_independent_mul_mem_span_of_integral_degree_le (p : ℕ) (hInt : IntegralCoordinateDegreeBound.{u} p) [CharP Λ p] (Lsub : Subfield Λ) (hκL : κ ≤ Lsub)
    (hσ : ∀ i, σ i ∈ Lsub) {j : ℕ} (u : Fin j → Λ) (hu : ∀ i, u i ∈ κ)
    (hspan : ∀ x ∈ κ, ∃ c : (Fin j → Fin p) → Λ, (∀ I, c I ∈ κ) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * c I ^ p)
    (hind : ∀ c : (Fin j → Fin p) → Λ, (∀ I, c I ∈ κ) →
      ∑ I, (∏ i, u i ^ (I i : ℕ)) * c I ^ p = 0 → ∀ I, c I = 0)
    (hinj : ∀ P : MvPolynomial (Fin e) κ, MvPolynomial.aeval σ P = 0 → P = 0)
    (N0 : ℕ) (hbound : ∀ (f : ℕ) (b : Fin f → Λ), (∀ i, b i ∈ Lsub) → MvPolyIndependent κ σ b → f ≤ N0) :
    ∃ (f : ℕ) (b : Fin f → Λ), (∀ i, b i ∈ Lsub) ∧ MvPolyIndependent κ σ b ∧ ∃ (Δ : Λ) (C : ℕ), Δ ≠ 0 ∧
      ∀ (m : ℕ) (x : Λ), x ∈ Lsub → ∀ g : Polynomial (MvPolynomial (Fin e) κ), g.Monic →
        g.eval₂ (MvPolynomial.aeval σ).toRingHom x = 0 →
        (∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * m) →
        Δ * x ∈ Submodule.span κ (Set.range (fun q : (exponentsTotalDegreeLE e (m + C)) × Fin f =>
          ((q.1 : Fin e →₀ ℕ).prod fun k d => σ k ^ d) * b q.2)) := by
  classical
  haveI : CharP κ p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff Λ p x, ← map_natCast κ.subtype x]
    exact (map_eq_zero_iff κ.subtype Subtype.val_injective).symm⟩
  let incl : κ →+* Lsub := Subfield.inclusion hκL
  let ψL : MvPolynomial (Fin e) κ →+* Lsub := MvPolynomial.eval₂Hom incl (fun i => ⟨σ i, hσ i⟩)
  letI : Algebra (MvPolynomial (Fin e) κ) Lsub := ψL.toAlgebra
  have hψ : ∀ P, ((ψL P : Lsub) : Λ) = MvPolynomial.aeval σ P := by
    intro P
    rw [MvPolynomial.aeval_def]
    change Lsub.subtype (MvPolynomial.eval₂ incl _ P) = _
    rw [MvPolynomial.eval₂_comp_left]; rfl
  have hsmul : ∀ (P : MvPolynomial (Fin e) κ) (x : Lsub),
      ((P • x : Lsub) : Λ) = MvPolynomial.aeval σ P * x := by
    intro P x; rw [Algebra.smul_def, Subfield.coe_mul, ← hψ]; rfl
  let Q : ℕ → Prop := fun f => ∃ b : Fin f → Λ, (∀ i, b i ∈ Lsub) ∧ MvPolyIndependent κ σ b
  have hQ0 : Q 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  set f := Nat.findGreatest Q N0
  obtain ⟨b, hbL, hbI⟩ : Q f := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ¬ Q (f + 1) := by
    intro hQ
    by_cases hle : f + 1 ≤ N0
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self f) hle hQ
    · obtain ⟨b', hb'L, hb'I⟩ := hQ; exact hle (hbound _ b' hb'L hb'I)
  let uκ : Fin j → κ := fun i => ⟨u i, hu i⟩
  have hsp' : ∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, basisMonomial uκ I * c I ^ p := by
    intro x
    obtain ⟨c, hcκ, hx⟩ := hspan x x.2
    refine ⟨fun I => ⟨c I, hcκ I⟩, Subtype.ext ?_⟩
    rw [hx]; simp [basisMonomial, uκ]
  have hind' : ∀ c : (Fin j → Fin p) → κ, ∑ I, basisMonomial uκ I * c I ^ p = 0 → c = 0 := by
    intro c hc
    have h1 := congrArg κ.subtype hc
    simp only [basisMonomial, uκ, map_sum, map_mul, map_prod, map_pow, map_zero, Subfield.coe_subtype] at h1
    funext I
    exact Subtype.ext (hind (fun I => c I) (fun I => (c I).2) h1 I)
  have hinjL : Function.Injective (algebraMap (MvPolynomial (Fin e) κ) Lsub) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply hinj
    rw [← hψ]; exact congrArg Subtype.val hP
  let bL : Fin f → Lsub := fun i => ⟨b i, hbL i⟩
  have hbLI : LinearIndependent (MvPolynomial (Fin e) κ) bL := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply hbI g
    have := congrArg Lsub.subtype hg
    simp only [map_sum, map_zero, Subfield.coe_subtype] at this
    simpa [hsmul, bL] using this
  have hrep : ∀ x : Lsub, ∃ (d : MvPolynomial (Fin e) κ) (c : Fin f → MvPolynomial (Fin e) κ),
      d ≠ 0 ∧ d • x = ∑ i, c i • bL i := by
    intro x
    have hnot : ¬ MvPolyIndependent κ σ (Fin.snoc (α := fun _ => Λ) b (x : Λ)) := fun h =>
      hmax ⟨Fin.snoc (α := fun _ => Λ) b (x : Λ), fun i => Fin.lastCases (by simp [x.2])
        (fun i => by simp [hbL i]) i, h⟩
    unfold MvPolyIndependent at hnot
    push_neg at hnot
    obtain ⟨P, hP, i, hi⟩ := hnot
    rw [Fin.sum_univ_castSucc] at hP
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hP
    have hlast : P (Fin.last f) ≠ 0 := by
      intro h0
      apply hi
      rw [h0, map_zero, zero_mul, add_zero] at hP
      have := hbI (fun k => P (Fin.castSucc k)) hP
      exact Fin.lastCases h0 (fun k => this k) i
    refine ⟨-P (Fin.last f), fun k => P (Fin.castSucc k), neg_ne_zero.2 hlast, Subtype.ext ?_⟩
    have e1 := hsmul (-P (Fin.last f)) x
    have e2 : ((∑ k, P (Fin.castSucc k) • bL k : Lsub) : Λ) = ∑ k, MvPolynomial.aeval σ (P (Fin.castSucc k)) * b k := by
      have := map_sum Lsub.subtype (fun k => P (Fin.castSucc k) • bL k) Finset.univ
      simp only [Subfield.coe_subtype] at this
      rw [this]; exact Finset.sum_congr rfl fun k _ => hsmul _ _
    rw [e1, e2, map_neg]
    linear_combination (-1 : Λ) * hP
  obtain ⟨Δ, C, hΔ, hΔp⟩ := hInt κ j uκ hsp' hind' e f Lsub bL hinjL hbLI hrep
  refine ⟨f, b, hbL, hbI, MvPolynomial.aeval σ Δ, C, fun h0 => hΔ (hinj _ h0), ?_⟩
  intro m x hx g hgm hgx hgd
  have hcoe : ∀ y : Lsub, ((Polynomial.aeval y g : Lsub) : Λ) =
      g.eval₂ (MvPolynomial.aeval σ).toRingHom (y : Λ) := by
    intro y
    rw [Polynomial.aeval_def]
    change Lsub.subtype (g.eval₂ (algebraMap _ Lsub) y) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun P => by
      simp only [RingHom.coe_comp, Function.comp_apply, Subfield.coe_subtype]
      rw [RingHom.algebraMap_toAlgebra]; exact hψ _
  have hax : Polynomial.aeval (⟨x, hx⟩ : Lsub) g = 0 := Subtype.ext (by rw [hcoe]; exact hgx)
  obtain ⟨c, hcd, hc⟩ := hΔp m ⟨x, hx⟩ g hgm hax hgd
  have hc' : MvPolynomial.aeval σ Δ * x = ∑ i, MvPolynomial.aeval σ (c i) * b i := by
    have := congrArg Lsub.subtype hc
    simp only [map_sum, Subfield.coe_subtype] at this
    rw [hsmul] at this
    rw [this]; exact Finset.sum_congr rfl fun k _ => hsmul _ _
  rw [hc']
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [aeval_eq_sum_support_coeff_mul_prod, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hIm : I ∈ exponentsTotalDegreeLE e (m + C) :=
    mem_exponentsTotalDegreeLE.2 ((MvPolynomial.le_totalDegree hI).trans (hcd i))
  have : (((c i).coeff I : κ) : Λ) * (I.prod fun k d => σ k ^ d) * b i =
      ((c i).coeff I) • ((((⟨I, hIm⟩ : exponentsTotalDegreeLE e (m + C)) : Fin e →₀ ℕ).prod fun k d => σ k ^ d) * b i) := by
    change _ = (((c i).coeff I : κ) : Λ) * _; ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨I, hIm⟩, i), rfl⟩)

end

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
