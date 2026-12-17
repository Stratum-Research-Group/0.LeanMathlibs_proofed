import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationMemPow
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ParameterIdealCompleteness
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionNoetherian
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionRegularLocalRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PrimeRegularParameter
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionPBasis
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_pos_mul_valuation_coeff_pow_le_of_isThick {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω)
    (L : IntermediateField κ Ω) (hthick : IsThick p (Desingularization.restrict w L)) (R : Subalgebra κ L) [IsFractionRing R L]
    {n : ℕ} (t : Fin n → R) (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : (Fin n → Fin p) → R) (I : Fin n → Fin p),
      c * w (((a I : R) : L) : Ω) ^ p ≤ w ((((∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p : R)) : L) : Ω) := by
  classical
  set eq := Fintype.equivFin (Fin n → Fin p) with heq
  set N := Fintype.card (Fin n → Fin p)
  let b : Fin N → L := fun k => ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t (eq.symm k) : R) : L)
  have hsum : ∀ a : (Fin n → Fin p) → R,
      ∑ k, b k * ((a (eq.symm k) : R) : L) ^ p = ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p : R) : L) := by
    intro a
    have h1 : ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p : R) : L) =
        ∑ I, ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I : R) : L) * ((a I : R) : L) ^ p := by
      push_cast; rfl
    rw [h1, ← Equiv.sum_comp eq.symm]
  have hind : Desingularization.LogResolution.ThickLocalUniformization.IsPIndependent p b := by
    intro a ha
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ a
    choose r hr using fun k => hd k (Finset.mem_univ k)
    have h0 : ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * r (eq I) ^ p = 0 := by
      apply IsFractionRing.injective R L
      rw [map_zero]
      have : ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * r (eq I) ^ p : R) : L) = (d : L) ^ p * ∑ k, b k * a k ^ p := by
        rw [← hsum (fun I => r (eq I))]
        simp only [Equiv.apply_symm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := hr k
        simp only [Algebra.smul_def] at this
        change ((r k : R) : L) = _ at this
        rw [this, show algebraMap R L (d : R) = ((d : R) : L) from rfl]
        ring
      exact this.trans (by rw [ha, mul_zero])
    obtain ⟨_, -, huniq⟩ := ht 0
    have hr0 : (fun I => r (eq I)) = fun _ => 0 := by
      have e1 := huniq (fun I => r (eq I)) h0.symm
      have e2 := huniq (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
      rw [e1, e2]
    intro k
    have hrk : r k = 0 := by simpa using congr_fun hr0 (eq.symm k)
    have := hr k
    rw [hrk, map_zero, Algebra.smul_def] at this
    have hd0 : algebraMap R L (d : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    exact (mul_eq_zero.mp this.symm).resolve_left hd0
  obtain ⟨c, hc, hcb⟩ := hthick N b hind
  refine ⟨c, hc, fun a I => ?_⟩
  have h1 := hcb (fun k => ((a (eq.symm k) : R) : L)) (eq I)
  simp only [Equiv.symm_apply_apply] at h1
  rw [hsum a] at h1
  exact h1

theorem fin_append_comp {α β : Type*} (f : α → β) {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    Fin.append (f ∘ u) (f ∘ v) = f ∘ Fin.append u v := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp

theorem chartCompletionIsRegular : ChartCompletionIsRegular.{u} p := by
  intro Ω _ _ _ w hw κ L hκ hvff hthick R m z hreg k₀ hk₀
  obtain ⟨hrl, hess, hfrac, hdom, hmax, hspan, hdim⟩ := hreg
  have := hrl
  have := hess
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  let i : R →+* Ω := (algebraMap L Ω).comp (algebraMap R L)
  have hi : ∀ r : R, i r = ((r : L) : Ω) := fun _ => rfl
  let A : Subring Ω := (R.map L.val).toSubring
  have hA : ∀ a ∈ A, w a ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact hdom ⟨r, hr⟩
  have hk : ∀ a : k₀, (a : Ω) ∈ valuationClosure w (A : Set Ω) := hk₀
  let S : Subalgebra k₀ Ω := closureSubalgebra k₀ A hA hk
  let j : S →+* Ω := S.val.toRingHom
  have hιmem : ∀ r : R, i r ∈ S := fun r => mem_valuationClosure_of_mem ⟨(r : L), r.2, rfl⟩
  let ι : R →+* S := i.codRestrict S hιmem
  have hrange : Set.range i = (A : Set Ω) := by
    ext x; constructor
    · rintro ⟨r, rfl⟩; exact ⟨(r : L), r.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have h : CompletionSetting w i j ι z := by
    refine ⟨hw, Subtype.val_injective, fun r => rfl, fun x => ?_, fun r => hdom r, fun r => hmax r, hspan,
      fun N => ?_⟩
    · rw [hrange]
      exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    · exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.smallValuationMemPowOfRegularModel (p := p) Ω w hw κ L hκ hvff hthick R z
        ⟨hrl, hess, hfrac, hdom, hmax, hspan, hdim⟩ N
  have hfrobR : (frobenius R p).Finite := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType κ R hκ
  have : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap κ (ResidueField R)).injective p
  have hfrobQ : (frobenius (ResidueField R) p).Finite := by
    have h1 : ((residue R).comp (frobenius R p)).Finite :=
      (RingHom.Finite.of_surjective _ residue_surjective).comp hfrobR
    have h2 : (residue R).comp (frobenius R p) = (frobenius (ResidueField R) p).comp (residue R) := by
      ext x; simp [frobenius_def]
    rw [h2] at h1
    exact RingHom.Finite.of_comp_finite h1
  obtain ⟨⟨e, Wb, hWb⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) (ResidueField R) hfrobQ
  choose W hW using fun k => residue_surjective (R := R) (Wb k)
  have hWc : residue R ∘ W = Wb := funext hW
  have ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Fin.append z W) :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift R hrl hfrobR m e z W hspan hdim (hWc ▸ hWb)
  obtain ⟨c, hc, hth⟩ := exists_pos_mul_valuation_coeff_pow_le_of_isThick w κ L hthick R (Fin.append z W) ht
  have hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N := h.exists_sub_mem_parameterIdeal_pow
  have hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt
  have hJc : IsAdicComplete (parameterIdeal ι z) S := h.isAdicComplete_parameterIdeal
  have hloc : IsLocalRing S := h.isLocalRing
  have hjz : parameterIdeal ι z = maximalIdeal S := h.parameterIdeal_eq_maximalIdeal
  have hnoeth : IsNoetherianRing S := h.isNoetherianRing hdec hJc
  have hdimS : ringKrullDim S = m := h.ringKrullDim_eq hdim hjz hsmall hdec
  have hregS : IsRegularLocalRing S := h.isRegularLocalRing hdim hjz hsmall hdec
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (ι ∘ Fin.append z W) := h.isPBasis_comp_of_isThick (p := p) (Fin.append z W) ht c hc (fun a I => hth a I)
  have hrpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (residue S ∘ (ι ∘ W)) := h.isPBasis_residue_comp (p := p) W (hWc ▸ hWb)
  refine ⟨S, ι ∘ z, e, ι ∘ W, rfl, fun k => rfl, hregS, hdimS, hjz, hjz ▸ hJc, fun s => h.valuation_image_le_one s,
    fun s => h.mem_maximalIdeal_iff_valuation_lt_one s, fun s => h.exists_valuation_sub_lt_one s, hrpb, ?_, fun k => prime_of_span_eq_maximalIdeal (ι ∘ z) hjz hdimS k⟩
  rw [fin_append_comp]
  exact hpb

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
