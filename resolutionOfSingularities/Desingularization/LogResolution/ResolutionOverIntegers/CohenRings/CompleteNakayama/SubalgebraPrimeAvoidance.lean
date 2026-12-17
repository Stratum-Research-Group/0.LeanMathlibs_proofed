import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscLiftsAgreeingOnSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SubalgebraUnitAvoidingPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence MvPolynomial
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent (IsLaurentPolynomial isLaurentPolynomial_eval isLaurentPolynomial_inv isLaurentPolynomial_add isLaurentPolynomial_mul invertibleMonomialPolynomial invertibleMonomial eval_invertibleMonomialPolynomial coeff_mul_eq_of_algebraicIndependent eval_mem_of_coeff_mem
  exists_pow_mul_mem_of_mem_adjoin_inv coe_ne_zero_of_isUnit)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_mem_subalgebra_not_mem_prime_mul_mem {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r)) (ι : K →ₐ[Λ] Kh)
    (X : Fin r → Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X)
    (hprod : IsProductDoubleChartOver F FGh ι X D zc) (q : Ideal D.R) [hq : q.IsPrime] (y : K) (c : D.R) (hc : c ∉ q)
    (hcy : (c : Kh) * ι y ∈ D.R) :
    ∃ s ∈ zc.A, ∃ hs : ι s ∈ D.R, (⟨ι s, hs⟩ : D.R) ∉ q ∧ s * y ∈ zc.A := by
  classical
  obtain ⟨I, J, μ, e, lam, phi, h₀, -, -, hlam, hXu, -, hind, ⟨B₀, hB₀, hh₀, hh₀0, hDR⟩, -⟩ := hprod
  let v : ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) → Kh :=
    Sum.elim (fun i => ((lam i.1 : D.R) : Kh)) (Sum.elim (fun i => X i.1) (fun k => ((phi k : D.R) : Kh)))
  let inv : ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun _ => True) (fun _ => False))
  let ιA : zc.A →+* Kh := ι.toRingHom.comp zc.A.val.toRingHom
  have hB0le : ∀ z ∈ B₀, z ∈ D.R := fun z hz => by rw [hDR]; exact Algebra.subset_adjoin (Or.inl hz)
  have hιA : ∀ a : zc.A, ι (a : K) ∈ B₀ := fun a => by
    rw [hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))
  have hev : ∀ f : MvPolynomial _ zc.A, IsLaurentPolynomial ιA v inv (eval₂ ιA v f) := fun f => isLaurentPolynomial_eval f
  have claim : ∀ b ∈ B₀, IsLaurentPolynomial ιA v inv b := by
    intro b hb
    rw [hB₀] at hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩
      · have := hev (C a); rw [eval₂_C] at this; exact this
      · have := hev (MvPolynomial.X (Sum.inl ⟨i, hi⟩)); rw [eval₂_X] at this; exact this
      · exact isLaurentPolynomial_inv (s := (Sum.inl ⟨i, hi⟩ : {i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e)) trivial (coe_ne_zero_of_isUnit (hlam i hi).1)
      · have := hev (MvPolynomial.X (Sum.inr (Sum.inl ⟨i, hi⟩))); rw [eval₂_X] at this; exact this
      · obtain ⟨z, hz, hzu⟩ := hXu i hi
        refine isLaurentPolynomial_inv (s := (Sum.inr (Sum.inl ⟨i, hi⟩) : {i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e)) trivial ?_
        show X i ≠ 0
        rw [← hz]; exact coe_ne_zero_of_isUnit hzu
      · have := hev (MvPolynomial.X (Sum.inr (Sum.inr k))); rw [eval₂_X] at this; exact this
    | algebraMap r =>
      have := hev (C (algebraMap Λ zc.A r)); rw [eval₂_C] at this
      convert this using 1
      simp [ιA, AlgHom.commutes]
    | add x y _ _ hx hy => exact isLaurentPolynomial_add hx hy
    | mul x y _ _ hx hy => exact isLaurentPolynomial_mul hx hy
  let ιR : zc.A →+* D.R := ιA.codRestrict D.R (fun a => hB0le _ (hιA a))
  let vR : ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) → D.R :=
    Sum.elim (fun i => lam i.1) (Sum.elim (fun i => (hXu i.1 i.2).choose) (fun k => phi k))
  let ψ : MvPolynomial _ zc.A →+* D.R := eval₂Hom ιR vR
  have hψ : ∀ f, ((ψ f : D.R) : Kh) = eval₂ ιA v f := by
    have h : (D.R.val.toRingHom).comp ψ = eval₂Hom ιA v := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_)
      · simp [ψ, ιR]
      · rcases s with i | i | k
        · simp [ψ, vR, v]
        · simp only [ψ, vR, v, RingHom.comp_apply, eval₂Hom_X', Sum.elim_inr, Sum.elim_inl]
          exact (hXu i.1 i.2).choose_spec.1
        · simp [ψ, vR, v]
    intro f
    exact congrArg (fun g : MvPolynomial _ zc.A →+* Kh => g f) h
  have hcR : (c : Kh) ∈ Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹}) := by rw [← hDR]; exact c.2
  have hcyR : (c : Kh) * ι y ∈ Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹}) := by rw [← hDR]; exact hcy
  obtain ⟨N₁, hN₁⟩ := exists_pow_mul_mem_of_mem_adjoin_inv B₀ hh₀ hh₀0 hcR
  obtain ⟨N₂, hN₂⟩ := exists_pow_mul_mem_of_mem_adjoin_inv B₀ hh₀ hh₀0 hcyR
  have hb : h₀ ^ (N₁ + N₂) * (c : Kh) ∈ B₀ := by
    rw [pow_add, mul_comm (h₀ ^ N₁), mul_assoc]; exact B₀.mul_mem (B₀.pow_mem hh₀ _) hN₁
  have hby : h₀ ^ (N₁ + N₂) * (c : Kh) * ι y ∈ B₀ := by
    have e : h₀ ^ (N₁ + N₂) * (c : Kh) * ι y = h₀ ^ N₁ * (h₀ ^ N₂ * ((c : Kh) * ι y)) := by ring
    rw [e]; exact B₀.mul_mem (B₀.pow_mem hh₀ _) hN₂
  obtain ⟨Na, F0, eF⟩ := claim _ hb
  obtain ⟨Nb, G0, eG⟩ := claim _ hby
  set F := invertibleMonomialPolynomial (BaseRing := zc.A) inv ^ Nb * F0 with hF
  set G := invertibleMonomialPolynomial (BaseRing := zc.A) inv ^ Na * G0 with hG
  have heq : eval₂ ιA v F * ι.toRingHom y = eval₂ ιA v G := by
    rw [hF, hG, eval₂_mul, eval₂_mul, eval₂_pow, eval₂_pow, eval_invertibleMonomialPolynomial, ← eG]
    rw [mul_assoc, ← eF]
    change invertibleMonomial v inv ^ Nb * (invertibleMonomial v inv ^ Na * (h₀ ^ (N₁ + N₂) * (c : Kh)) * ι y) = _
    ring
  have hcoef : ∀ μ', ((coeff μ' F : zc.A) : K) * y = ((coeff μ' G : zc.A) : K) :=
    coeff_mul_eq_of_algebraicIndependent ι.toRingHom zc.A.val.toRingHom rfl hind heq
  have hh₀R : h₀ ∈ D.R := hB0le _ hh₀
  have hh₀iR : h₀⁻¹ ∈ D.R := by rw [hDR]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hh₀q : (⟨h₀, hh₀R⟩ : D.R) ∉ q := by
    intro hm
    have h1 : (⟨h₀, hh₀R⟩ : D.R) * ⟨h₀⁻¹, hh₀iR⟩ = 1 := Subtype.ext (by simp [hh₀0])
    exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (h1 ▸ q.mul_mem_right _ hm))
  have hMq : ψ (invertibleMonomialPolynomial inv) ∉ q := by
    unfold invertibleMonomialPolynomial
    rw [map_prod]
    intro hm
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.1 hm
    rcases s with i | i | k
    · rw [if_pos (show inv (Sum.inl i) from trivial)] at hs
      exact hq.ne_top (q.eq_top_of_isUnit_mem hs (by simpa [ψ, vR] using (hlam i.1 i.2).1))
    · rw [if_pos (show inv (Sum.inr (Sum.inl i)) from trivial)] at hs
      exact hq.ne_top (q.eq_top_of_isUnit_mem hs (by simpa [ψ, vR] using (hXu i.1 i.2).choose_spec.2))
    · rw [if_neg (show ¬ inv (Sum.inr (Sum.inr k)) from fun h => h), map_one] at hs
      exact hq.ne_top ((Ideal.eq_top_iff_one q).2 hs)
  have hψF : ψ F = ψ (invertibleMonomialPolynomial inv) ^ (Na + Nb) * ((⟨h₀, hh₀R⟩ : D.R) ^ (N₁ + N₂) * c) := by
    apply Subtype.ext
    rw [hψ, hF, eval₂_mul, eval₂_pow, eval_invertibleMonomialPolynomial, ← eF]
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hψ, eval_invertibleMonomialPolynomial]
    ring
  have hFq : ψ F ∉ q := by
    rw [hψF]
    intro hm
    rcases hq.mem_or_mem hm with h | h
    · exact hMq (hq.mem_of_pow_mem _ h)
    · rcases hq.mem_or_mem h with h' | h'
      · exact hh₀q (hq.mem_of_pow_mem _ h')
      · exact hc h'
  have hex : ∃ μ', ψ (C (coeff μ' F)) ∉ q := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hFq (eval_mem_of_coeff_mem ψ q F hn)
  obtain ⟨μ', hμ⟩ := hex
  have hsR : ι ((coeff μ' F : zc.A) : K) ∈ D.R := hB0le _ (hιA _)
  refine ⟨_, (coeff μ' F).2, hsR, ?_, ?_⟩
  · have e : (⟨ι ((coeff μ' F : zc.A) : K), hsR⟩ : D.R) = ψ (C (coeff μ' F)) := Subtype.ext (by rw [hψ, eval₂_C]; rfl)
    rw [e]; exact hμ
  · rw [hcoef μ']; exact (coeff μ' G).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltFieldNorm
