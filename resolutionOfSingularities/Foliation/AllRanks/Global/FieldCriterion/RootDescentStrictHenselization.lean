import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.Curves.LocalToGlobal.StrictHenselisationResidueMap

noncomputable section

universe u

open Polynomial IsLocalRing Classical

namespace Foliation.AllRanks.Global.FieldCriterion

section Gen

variable (k E : Type u) [Field k] [Field E] [Algebra k E]

def IntegralClosureStrictHenselizationLocal [CharZero k] : Prop :=
  ∀ (hac : IsAlgClosed E) (V : ValuationSubring E)
    (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (S : Subalgebra k E) (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) (y : E),
    IsIntegral (Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn) y → V.valuation y = 1 →
      IsIntegral (Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn) y⁻¹

def RootInStrictHenselizationAdjoin [CharZero k] : Prop :=
  IsAlgClosed k → ∀ (hac : IsAlgClosed E) (V : ValuationSubring E)
    (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (S : Subalgebra k E) (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) (u w a b a' b' : E) (n : ℕ),
    IsIntegral S a → IsIntegral S b → V.valuation b = 1 → u = a / b →
    IsIntegral S a' → IsIntegral S b' → V.valuation b' = 1 → u⁻¹ = a' / b' → 0 < n → w ^ n = u →
      w ∈ IntermediateField.adjoin k ((Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn : Set E) ∪ {u})

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_of_ringHom_compat {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Algebra R₁ E] [Algebra R₂ E]
    (f : R₁ →+* R₂) (hf : ∀ r, algebraMap R₂ E (f r) = algebraMap R₁ E r) {x : E} (hx : IsIntegral R₁ x) :
    IsIntegral R₂ x := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map f, hpm.map f, ?_⟩
  rw [eval₂_map]
  have e : (algebraMap R₂ E).comp f = algebraMap R₁ E := RingHom.ext hf
  rw [e]; exact hp

theorem isIntegral_mono_subalgebra {A B : Subalgebra k E} (h : A ≤ B) {x : E} (hx : IsIntegral A x) : IsIntegral B x :=
  isIntegral_of_ringHom_compat (Subalgebra.inclusion h).toRingHom (fun _ => rfl) hx

theorem valuation_eval_lt_one_of_coeff (V : ValuationSubring E) (p : E[X]) (hp : ∀ i, V.valuation (p.coeff i) < 1) {x : E}
    (hx : x ∈ V) : V.valuation (p.eval x) < 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
  rw [_root_.map_mul, _root_.map_pow]
  have h1 : V.valuation x ≤ 1 := (V.valuation_le_one_iff x).2 hx
  calc V.valuation (p.coeff i) * V.valuation x ^ i ≤ V.valuation (p.coeff i) * 1 :=
        mul_le_mul' le_rfl (pow_le_one' h1 i)
    _ < 1 := by rw [mul_one]; exact hp i

section NFs

variable [CharZero k] {hac : IsAlgClosed E} {V : ValuationSubring E}
  {htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1}
  {S : Subalgebra k E} {hS : ∀ s ∈ S, s ∈ V} {hSn : IsIntegrallyClosed S}

theorem exists_mem_strictHenselizationAlongValuation_valuation_sub_lt_one (x : E) (hx : IsIntegral (Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn) x) :
    ∃ h ∈ Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn, V.valuation (x - h) < 1 := by
  set H := Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn with hHdef
  haveI : IsAlgClosed (ResidueField H) := Curves.LocalToGlobal.StrictHenselisationInClosure.isAlgClosed_residueField_strictHenselizationAlongValuation
  have hHV : ∀ c ∈ H, c ∈ V := fun c hc => Curves.LocalToGlobal.StrictHenselisationInClosure.mem_valuationSubring_of_mem_strictHenselizationAlongValuation hc
  have hxV : x ∈ V := isIntegral_mem_valuationSubring V hHV hx
  obtain ⟨p, hpm, hp⟩ := hx
  set pb := p.map (residue H) with hpb
  have hpbm : pb.Monic := hpm.map _
  have hsplit := (IsAlgClosed.splits pb).eq_prod_roots_of_monic hpbm
  choose l hl using fun c : ResidueField H => residue_surjective c
  set q : H[X] := (pb.roots.map (fun c => X - C (l c))).prod with hq
  have hqmap : q.map (residue H) = pb := by
    rw [hq, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [hsplit]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp [hl]
  have hcoef : ∀ i, V.valuation (((p - q).map (algebraMap H E)).coeff i) < 1 := by
    intro i
    rw [coeff_map]
    have h0 : residue H ((p - q).coeff i) = 0 := by
      rw [← coeff_map, Polynomial.map_sub, hqmap, ← hpb, sub_self, coeff_zero]
    have hm : (p - q).coeff i ∈ maximalIdeal H := (residue_eq_zero_iff _).1 h0
    exact (Curves.LocalToGlobal.StrictHenselisationInClosure.mem_maximalIdeal_strictHenselizationAlongValuation _).1 hm
  have hlt := valuation_eval_lt_one_of_coeff V _ hcoef hxV
  have hev : ((p - q).map (algebraMap H E)).eval x = - aeval x q := by
    rw [eval_map, eval₂_sub, hp, zero_sub, aeval_def]
  rw [hev, Valuation.map_neg] at hlt
  have hprod : aeval x q = (pb.roots.map (fun c => x - ((l c : H) : E))).prod := by
    rw [hq, _root_.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  rw [hprod, _root_.map_multiset_prod, Multiset.map_map] at hlt
  by_contra hno
  push_neg at hno
  have hall : ∀ c ∈ pb.roots, (V.valuation ∘ fun c => x - ((l c : H) : E)) c = 1 := by
    intro c _
    have hle : V.valuation (x - ((l c : H) : E)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (V.sub_mem hxV (hHV _ (l c).2))
    exact le_antisymm hle (hno _ (l c).2)
  rw [Multiset.prod_eq_one (fun z hz => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hz
    exact hall c hc)] at hlt
  exact lt_irrefl _ hlt

end NFs

theorem rootInStrictHenselizationAdjoin_of_integralClosureLocal [CharZero k] (hL : IntegralClosureStrictHenselizationLocal k E) : RootInStrictHenselizationAdjoin k E := by
  intro hk hac V htriv S hS hSn u w a b a' b' n ha hb hbv hu ha' hb' hbv' hu' hn hw
  have := hac
  set H := Curves.LocalToGlobal.strictHenselizationAlongValuation hac htriv S hS hSn with hHdef
  set M := IntermediateField.adjoin k ((H : Set E) ∪ {u}) with hMdef
  letI : Algebra M E := M.toAlgebra
  letI : Module.IsTorsionFree M E := DivisionSemiring.to_moduleIsTorsionFree
  have hHV : ∀ c ∈ H, c ∈ V := fun c hc => Curves.LocalToGlobal.StrictHenselisationInClosure.mem_valuationSubring_of_mem_strictHenselizationAlongValuation hc
  have hSH : S ≤ H := Curves.LocalToGlobal.StrictHenselisationInClosure.le_strictHenselizationAlongValuation
  have hHM : ∀ x ∈ H, x ∈ M := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have huM : u ∈ M := IntermediateField.subset_adjoin k _ (Or.inr rfl)
  by_cases hu0 : u = 0
  · have hw0 : w = 0 := (pow_eq_zero_iff hn.ne').1 (hw.trans hu0)
    rw [hw0]; exact M.zero_mem
  have hw0 : w ≠ 0 := by rintro rfl; exact hu0 (by rw [← hw, zero_pow hn.ne'])
  have hinvI : ∀ x : E, IsIntegral H x → V.valuation x = 1 → IsIntegral H x⁻¹ :=
    fun x hx hv => hL hac V htriv S hS hSn x hx hv
  have huI : IsIntegral H u := by
    rw [hu, div_eq_mul_inv]
    exact (isIntegral_mono_subalgebra hSH ha).mul (hinvI b (isIntegral_mono_subalgebra hSH hb) hbv)
  have hu'I : IsIntegral H u⁻¹ := by
    rw [hu', div_eq_mul_inv]
    exact (isIntegral_mono_subalgebra hSH ha').mul (hinvI b' (isIntegral_mono_subalgebra hSH hb') hbv')
  have hwI : IsIntegral H w := IsIntegral.of_pow hn (by rw [hw]; exact huI)
  have hw'I : IsIntegral H w⁻¹ := IsIntegral.of_pow hn (by rw [inv_pow, hw]; exact hu'I)
  have hwv : V.valuation w = 1 := by
    have h1 := (V.valuation_le_one_iff _).2 (isIntegral_mem_valuationSubring V hHV hwI)
    have h2 := (V.valuation_le_one_iff _).2 (isIntegral_mem_valuationSubring V hHV hw'I)
    refine Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V h1 h2 ?_
    rw [← _root_.map_mul, mul_inv_cancel₀ hw0, _root_.map_one]
  obtain ⟨h, hhH, hwh⟩ := exists_mem_strictHenselizationAlongValuation_valuation_sub_lt_one (hac := hac) (htriv := htriv) (hS := hS) (hSn := hSn) w hwI
  have hhI : IsIntegral H h := by
    have := (isIntegral_algebraMap : IsIntegral H (algebraMap H E ⟨h, hhH⟩))
    simpa using this
  let ι : H →+* M :=
    { toFun := fun x => ⟨x, hHM x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hι : ∀ r : H, algebraMap M E (ι r) = algebraMap H E r := fun _ => rfl
  have hwMI : IsIntegral M w := isIntegral_of_ringHom_compat ι hι hwI
  have hroot : ∀ w' : E, aeval w' (minpoly M w) = 0 → w' = w := by
    intro w' hw'
    have hdvd : minpoly M w ∣ (X ^ n - C (⟨u, huM⟩ : M)) :=
      minpoly.dvd M w (by simp [hw])
    have hw'n : w' ^ n = u := by
      obtain ⟨r, hr⟩ := hdvd
      have e := congrArg (aeval w') hr
      simp only [_root_.map_sub, _root_.map_pow, aeval_X, aeval_C, _root_.map_mul, hw', zero_mul] at e
      exact sub_eq_zero.1 e
    have hw'I : IsIntegral H w' := IsIntegral.of_pow hn (by rw [hw'n]; exact huI)
    have hw'V : w' ∈ V := isIntegral_mem_valuationSubring V hHV hw'I
    have hζ : (w' / w) ^ n = 1 := by rw [div_pow, hw'n, hw, div_self hu0]
    have hζI : IsIntegral k (w' / w) := IsIntegral.of_pow hn (by rw [hζ]; exact isIntegral_one)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k (w' / w)
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hζI))
    have hw'eq : w' = algebraMap k E c * w := by rw [hc, div_mul_cancel₀ _ hw0]
    have hmem : w' ∈ (minpoly M w).aroots E :=
      (mem_aroots).2 ⟨minpoly.ne_zero hwMI, hw'⟩
    set σ := (IntermediateField.algHomAdjoinIntegralEquiv M hwMI (K := E)).symm ⟨w', hmem⟩ with hσ
    have hσg : σ (IntermediateField.AdjoinSimple.gen M w) = w' :=
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen M hwMI _
    set xx : ↥(IntermediateField.adjoin M {w}) :=
      IntermediateField.AdjoinSimple.gen M w - algebraMap M _ (⟨h, hHM h hhH⟩ : M) with hxxdef
    have hxx : (xx : E) = w - h := by simp [xx]
    have hσx : σ xx = w' - h := by
      rw [hxxdef, _root_.map_sub, hσg, AlgHom.commutes]; rfl
    have hnear : V.valuation (w' - h) < 1 := by
      by_contra hcon
      have hle : V.valuation (w' - h) ≤ 1 :=
        (V.valuation_le_one_iff _).2 (V.sub_mem hw'V (hHV h hhH))
      have h1 : V.valuation (w' - h) = 1 := le_antisymm hle (not_lt.1 hcon)
      have hne : w' - h ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1
      obtain ⟨p, hpm, hp⟩ := hinvI _ (hw'I.sub hhI) h1
      have hxx0 : xx ≠ 0 := by intro h0; apply hne; rw [← hσx, h0, _root_.map_zero]
      have hcomp : (algebraMap M E).comp ι = algebraMap H E := RingHom.ext hι
      have h3 : aeval (σ xx⁻¹) (p.map ι) = 0 := by
        rw [map_inv₀, hσx, aeval_def, eval₂_map, hcomp]; exact hp
      have h4 : aeval xx⁻¹ (p.map ι) = 0 := by
        have hinj : Function.Injective σ := σ.toRingHom.injective
        apply hinj
        rw [_root_.map_zero, ← Polynomial.aeval_algHom_apply]; exact h3
      have h5 : aeval ((w - h)⁻¹) (p.map ι) = 0 := by
        have := Polynomial.aeval_algHom_apply (IntermediateField.val (IntermediateField.adjoin M {w})) xx⁻¹ (p.map ι)
        rw [h4, _root_.map_zero] at this
        rw [← this]; simp [hxx]
      have hinvint : IsIntegral H (w - h)⁻¹ := by
        refine ⟨p, hpm, ?_⟩
        rw [aeval_def, eval₂_map, hcomp] at h5; exact h5
      have hinvV := (V.valuation_le_one_iff _).2 (isIntegral_mem_valuationSubring V hHV hinvint)
      have hwh0 : w - h ≠ 0 := by rw [← hxx]; exact_mod_cast hxx0
      have hl : V.valuation ((w - h) * (w - h)⁻¹) < 1 := by
        rw [_root_.map_mul]
        calc V.valuation (w - h) * V.valuation (w - h)⁻¹ ≤ V.valuation (w - h) * 1 :=
              mul_le_mul' le_rfl hinvV
          _ < 1 := by rw [mul_one]; exact hwh
      rw [mul_inv_cancel₀ hwh0, _root_.map_one] at hl
      exact lt_irrefl _ hl
    have hdiff : V.valuation (w' - w) < 1 := by
      have e : w' - w = (w' - h) - (w - h) := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hnear hwh)
    by_contra hne
    have hc1 : c ≠ 1 := by rintro rfl; apply hne; rw [hw'eq, _root_.map_one, one_mul]
    have e : w' - w = algebraMap k E (c - 1) * w := by rw [hw'eq, _root_.map_sub, _root_.map_one]; ring
    rw [e, _root_.map_mul, htriv _ (sub_ne_zero.2 hc1), hwv, one_mul] at hdiff
    exact lt_irrefl _ hdiff
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have hsep : (minpoly M w).Separable := Irreducible.separable (minpoly.irreducible hwMI)
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := E) hsep (IsAlgClosed.splits _)
  have hle : Fintype.card ((minpoly M w).rootSet E) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro x y
    apply Subtype.ext
    rw [hroot x (mem_rootSet.1 x.2).2, hroot y (mem_rootSet.1 y.2).2]
  have hpos := minpoly.natDegree_pos hwMI
  have h1 : (minpoly M w).natDegree = 1 := by omega
  obtain ⟨m, hm⟩ := minpoly.natDegree_eq_one_iff.1 h1
  rw [← hm]; exact m.2

end Foliation.AllRanks.Global.FieldCriterion
