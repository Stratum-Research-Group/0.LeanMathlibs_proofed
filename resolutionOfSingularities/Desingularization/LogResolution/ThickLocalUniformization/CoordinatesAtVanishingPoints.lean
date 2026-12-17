import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PMonomialResidueBasis
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators IsLocalRing
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

variable {g K : Type u} [Field g] [Field K] [Algebra g K] {v : Valuation K ℝ≥0} {O : Subalgebra g K}

theorem valuation_le_one_of_mem_centerLocalization (hv : ∀ f ∈ O, v f ≤ 1) {f : K} (hf : f ∈ centerLocalization v O) : v f ≤ 1 := by
  obtain ⟨a, ha, b, -, hb, rfl⟩ := hf
  rw [map_div₀, hb, div_one]
  exact hv a ha

theorem isUnit_centerLocalization_iff (hv : ∀ f ∈ O, v f ≤ 1) (f : centerLocalization v O) : IsUnit f ↔ v (f : K) = 1 := by
  constructor
  · intro hu
    obtain ⟨u, hu'⟩ := hu.exists_right_inv
    have e : v (f : K) * v (u : K) = 1 := by rw [← map_mul, ← Subalgebra.coe_mul, hu']; simp
    refine le_antisymm (valuation_le_one_of_mem_centerLocalization hv f.2) ?_
    rw [← e]
    exact mul_le_of_le_one_right' (valuation_le_one_of_mem_centerLocalization hv u.2)
  · intro h1
    exact IsUnit.of_mul_eq_one ⟨_, inv_mem_centerLocalization f.2 h1⟩ (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_valuation_eq_one h1)))

theorem mem_nonunits_centerLocalization_iff (hv : ∀ f ∈ O, v f ≤ 1) (f : centerLocalization v O) : f ∈ nonunits (centerLocalization v O) ↔ v (f : K) < 1 := by
  rw [mem_nonunits_iff, isUnit_centerLocalization_iff hv]
  exact ⟨fun h => lt_of_le_of_ne (valuation_le_one_of_mem_centerLocalization hv f.2) h, ne_of_lt⟩

theorem isLocalRing_centerLocalization (hv : ∀ f ∈ O, v f ≤ 1) : IsLocalRing (centerLocalization v O) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => (mem_nonunits_centerLocalization_iff hv _).2
    (lt_of_le_of_lt (v.map_add _ _) (max_lt ((mem_nonunits_centerLocalization_iff hv a).1 ha) ((mem_nonunits_centerLocalization_iff hv b).1 hb)))

theorem isRingOfFractionsIn_centerLocalization : IsRingOfFractionsIn O (centerLocalization v O) := ⟨le_centerLocalization O, by
  rintro _ ⟨a, ha, b, hb, h1, rfl⟩
  exact ⟨b, hb, ne_zero_of_valuation_eq_one h1, inv_mem_centerLocalization (le_centerLocalization O hb) h1, by rwa [div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one h1)]⟩⟩

theorem exists_sum_pMonomial_sumElim_sub_mem {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (x : ι → R) (z : κ → R) (I : Ideal R) (hI : I ≠ ⊤) (hx : ∀ i, x i ∈ I)
    (a : (ι ⊕ κ → Fin p) → R) :
    ∃ b : (κ → Fin p) → R, ∑ J, pMonomial p (Sum.elim x z) J * a J ^ p - ∑ J, pMonomial p z J * b J ^ p ∈ I := by
  have : CharP (R ⧸ I) p := PIndependentReparametrization.charP_quotient I hI
  have h1 : Ideal.Quotient.mk I (∑ J, pMonomial p (Sum.elim x z) J * a J ^ p) ∈
      Subring.closure (Set.range (fun x : R ⧸ I => x ^ p) ∪ Set.range fun j => Ideal.Quotient.mk I (z j)) := by
    rw [PIndependentReparametrization.map_sum_pMonomial_mul_pow]
    refine PIndependentReparametrization.mem_subring_of_mem_pMonomialSumSet (p := p) (fun i => Ideal.Quotient.mk I (Sum.elim x z i)) _ ?_
      (fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨_, rfl⟩
    rintro (i | j)
    · rw [Sum.elim_inl, Ideal.Quotient.eq_zero_iff_mem.2 (hx i)]
      exact Subring.zero_mem _
    · exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
  obtain ⟨c, hc⟩ := PIndependentReparametrization.subring_closure_subset_pMonomialSumSet _ h1
  choose b hb using fun J => Ideal.Quotient.mk_surjective (c J)
  refine ⟨b, Ideal.Quotient.eq.1 ?_⟩
  rw [hc, PIndependentReparametrization.map_sum_pMonomial_mul_pow]
  simp only [hb]

theorem coe_sum_pMonomial_mul_pow {p : ℕ} [Fact p.Prime] {R : Subalgebra g K} {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (a : (ι → Fin p) → R) :
    ((∑ I, pMonomial p t I * a I ^ p : R) : K) = ∑ I, pMonomial p (fun i => (t i : K)) I * (a I : K) ^ p :=
  PIndependentReparametrization.map_sum_pMonomial_mul_pow R.val.toRingHom t a

theorem coordinatesAtPointsOfVanishing : CoordinatesAtPointsOfVanishing.{u} := by
  intro p _ g K _ _ _ _ O r c s x y W hO hfr ht hsp hpb v hv hx
  classical
  let R := centerLocalization v O
  have hR : PSpansWithin p (R : Set K) (Sum.elim x (Sum.elim y W)) :=
    pSpansWithin_of_isRingOfFractionsIn isRingOfFractionsIn_centerLocalization fun a ha => hasPBasisComponentsIn_of_le (le_centerLocalization O) (hsp a ha)
  have := isLocalRing_centerLocalization hv
  have : IsNoetherianRing R := isNoetherianRing_centerLocalization O hO
  have : CharP R p := R.val.toRingHom.charP Subtype.val_injective p
  have hm : ∀ f : R, f ∈ maximalIdeal R ↔ v (f : K) < 1 := fun f => mem_nonunits_centerLocalization_iff hv f
  let xR : Fin r → R := fun i => ⟨x i, le_centerLocalization O (ht (Sum.inl i))⟩
  let z : Fin c ⊕ Fin s → R := fun j => ⟨Sum.elim y W j, le_centerLocalization O (ht (Sum.inr j))⟩
  let I : Ideal R := Ideal.span (Set.range xR)
  have hI : I ≤ maximalIdeal R := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hm _).2 (hx i))
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hI))
  have hxz : (fun i => ((Sum.elim xR z i : R) : K)) = Sum.elim x (Sum.elim y W) := by
    funext i; cases i <;> rfl
  obtain ⟨S, b, h1, h2, h3, h4⟩ := PIndependentReparametrization.exists_subset_pMonomial_basis_mod_maximalIdeal (p := p) I hI z fun f => by
    obtain ⟨a, ha, e⟩ := hR f f.2
    obtain ⟨b, hb⟩ := exists_sum_pMonomial_sumElim_sub_mem xR z I hIt (fun i => Ideal.subset_span ⟨i, rfl⟩) fun J => (⟨a J, ha J⟩ : R)
    refine ⟨b, ?_⟩
    rwa [show f = ∑ J, pMonomial p (Sum.elim xR z) J * (⟨a J, ha J⟩ : R) ^ p from
      Subtype.ext (by rw [coe_sum_pMonomial_mul_pow, hxz]; exact e)]
  let eW : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let eY : Fin (Fintype.card {j // j ∉ S}) ≃ {j // j ∉ S} := (Fintype.equivFin _).symm
  let y0 : Fin c ⊕ Fin s → R := fun j => z j - ∑ J, pMonomial p (fun i : S => z i) J * b j J ^ p
  let W' : Fin (Fintype.card S) → R := (fun i : S => z i) ∘ eW
  let y' : Fin (Fintype.card {j // j ∉ S}) → R := fun j => y0 (eY j)
  have hcard : Fintype.card {j // j ∉ S} + Fintype.card S = c + s := by
    have := Fintype.card_subtype_compl fun j => j ∈ S
    have h5 := Fintype.card_subtype_le fun j => j ∈ S
    simp only [Fintype.card_sum, Fintype.card_fin] at this h5
    omega
  let T : Fin r ⊕ Fin _ ⊕ Fin _ → K := Sum.elim x (Sum.elim (fun j => (y' j : K)) fun l => (W' l : K))
  have hT : ∀ i, T i ∈ R := by
    rintro (i | j | l)
    exacts [(xR i).2, (y' j).2, (W' l).2]
  have hzS : ∀ i : S, HasPBasisComponentsIn p T R (z i : K) := fun i => by
    have := hasPBasisComponentsIn_self (p := p) hT (Sum.inr (Sum.inr (eW.symm i)))
    simpa [T, W'] using this
  have hspan : PSpansWithin p (R : Set K) T := fun f hf => by
    obtain ⟨a, ha, rfl⟩ := hR f hf
    refine hasPBasisComponentsIn_sum_pMonomial_mul_pow hT ?_ ha
    rintro (i | j)
    · exact hasPBasisComponentsIn_self (p := p) hT (Sum.inl i)
    · show HasPBasisComponentsIn p T R (z j : K)
      by_cases hj : j ∈ S
      · exact hzS ⟨j, hj⟩
      · have e : (z j : K) = (y' (eY.symm ⟨j, hj⟩) : K) +
            ∑ J, pMonomial p (fun i : S => (z i : K)) J * (b j J : K) ^ p := by
          rw [← coe_sum_pMonomial_mul_pow]; simp [y', y0]
        rw [e]
        exact hasPBasisComponentsIn_add T R (hasPBasisComponentsIn_self (p := p) hT (Sum.inr (Sum.inl _)))
          (hasPBasisComponentsIn_sum_pMonomial_mul_pow hT hzS fun J => (b j J).2)
  have hpbT : IsPBasis p T := by
    refine PthPowerFiniteness.PthPowerSubfield.isPBasis_of_forall_mem_closure p T (Fintype.card (Fin r ⊕ Fin c ⊕ Fin s))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      ⟨_, isPBasis_comp_equiv_symm p (Fintype.equivFin _) hpb⟩ fun f => ?_
    obtain ⟨a, ha, d, hd, rfl⟩ := hfr f
    by_cases hd0 : d = 0
    · rw [hd0, div_zero]
      exact Subring.zero_mem _
    obtain ⟨q, -, e⟩ := hspan _ (le_centerLocalization O (O.mul_mem ha (O.pow_mem hd (p - 1))))
    rw [div_eq_mul_pow_mul_inv_pow (p := p) _ _ hd0, e]
    have hp' : ∀ c : K, c ^ p ∈ Subring.closure ({x | ∃ a : K, x = a ^ p} ∪ Set.range T) :=
      fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)
    exact Subring.mul_mem _
      (PIndependentReparametrization.mem_subring_of_mem_pMonomialSumSet (p := p) T _ (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) hp' ⟨_, rfl⟩)
      (hp' _)
  refine ⟨_, _, fun j => y' j, fun l => W' l, hcard, fun i => ⟨(xR i).2, hx i⟩,
    fun j => ⟨(y' j).2, (hm _).1 (h3 _)⟩,
    fun l => (W' l).2, fun f hf hf1 => ?_, fun f hf => ?_, fun G hG hlt J => ?_, fun f _ => ?_, hspan⟩
  · obtain ⟨u, hu, u', hu', e⟩ := Submodule.mem_sup.1 (h4 ((hm ⟨f, hf⟩).2 hf1))
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
    obtain ⟨a', rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu'
    refine ⟨fun i => a i, fun j => a' (eY j), fun i => (a i).2, fun j => (a' _).2, ?_⟩
    have e' := congrArg Subtype.val e
    rw [← Equiv.sum_comp eY] at e'
    simpa [y', y0, xR] using e'.symm
  · obtain ⟨a, ha⟩ := h1 ⟨f, hf⟩
    refine ⟨fun J => a fun i => J (eW.symm i), fun J => (a _).2, ?_⟩
    have e := PIndependentReparametrization.sum_pMonomial_comp_equiv (p := p) eW (fun i : S => z i) fun J => a fun i => J (eW.symm i)
    simp only [Equiv.apply_symm_apply] at e
    rw [← e, hm, Subalgebra.coe_sub, coe_sum_pMonomial_mul_pow] at ha
    exact ha
  · have e := PIndependentReparametrization.sum_pMonomial_comp_equiv (p := p) eW (fun i : S => z i) fun J => (⟨G J, hG J⟩ : R)
    have h6 := h2 (fun J => (⟨G fun i => J (eW i), hG _⟩ : R)) (by rw [← e, hm, coe_sum_pMonomial_mul_pow]; exact hlt)
      fun i => J (eW.symm i)
    rw [hm] at h6
    simpa using h6
  · obtain ⟨a, ha, hu⟩ := hpbT f
    exact ⟨a, ⟨fun _ => trivial, ha⟩, fun a' h => hu a' h.2⟩

end Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
