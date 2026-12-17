import Foliation.Curves.LocalToGlobal.ValuationSubringSimpleRoots

open Polynomial

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev StrictHenselisationInClosure.fractionFieldIn (S : Subalgebra k E) : IntermediateField k E := IntermediateField.adjoin k (S : Set E)

theorem StrictHenselisationInClosure.mem_adjoin_add_mul_of_separating [CharZero k] (hac : IsAlgClosed E) (S : Subalgebra k E) {η1 η2 : E}
    {G1 : Polynomial S} (hG1 : G1.Monic) (hG1r : aeval η1 G1 = 0)
    (B : Polynomial (Polynomial S)) (hB : B.Monic)
    (hroot : (B.map (aeval η1).toRingHom).IsRoot η2) (c : k) (hc0 : c ≠ 0)
    (hc : ∀ r s : E, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s →
      r + algebraMap k E c * s = η1 + algebraMap k E c * η2 → r = η1) :
    η1 ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2} := by
  classical
  set K0 := fractionFieldIn S
  set cE := algebraMap k E c with hcE
  set η := η1 + cE * η2 with hη
  set M := IntermediateField.adjoin K0 {η} with hM
  have hCZ : CharZero E := (RingHom.charZero_iff (algebraMap k E).injective).1 inferInstance
  have hcE0 : cE ≠ 0 := by
    rw [hcE]; exact (_root_.map_ne_zero_iff _ (algebraMap k E).injective).2 hc0
  have hSM : ∀ s ∈ S, s ∈ M := fun s hs => by
    have h0 : s ∈ K0 := IntermediateField.subset_adjoin k _ hs
    exact M.algebraMap_mem (⟨s, h0⟩ : K0)
  have hcM : cE ∈ M := by
    have := M.algebraMap_mem (algebraMap k K0 c)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hηM : η ∈ M := IntermediateField.mem_adjoin_simple_self K0 η
  let φ : S →+* M :=
    { toFun := fun s => ⟨s, hSM s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : (algebraMap M E).comp φ = algebraMap S E := RingHom.ext fun _ => rfl
  have haev : ∀ (p : Polynomial S) (x : E), aeval x (p.map φ) = aeval x p := by
    intro p x
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hφ, ← eval₂_eq_eval_map, ← aeval_def]
  set d := B.natDegree with hd
  let ηM : M := ⟨η, hηM⟩
  let cM : M := ⟨cE, hcM⟩
  let qH : Polynomial M :=
    ∑ i ∈ Finset.range (d + 1), (B.coeff i).map φ * (C ηM - X) ^ i * C cM ^ (d - i)
  have hqH : ∀ r : E, aeval r qH =
      ∑ i ∈ Finset.range (d + 1), aeval r (B.coeff i) * (η - r) ^ i * cE ^ (d - i) := by
    intro r
    simp only [qH, _root_.map_sum, _root_.map_mul, _root_.map_pow, _root_.map_sub, aeval_C, aeval_X, haev]
    rfl
  have hG2 : ∀ r s : E, cE ^ d * eval s (B.map (aeval r).toRingHom) =
      ∑ i ∈ Finset.range (d + 1), aeval r (B.coeff i) * (cE * s) ^ i * cE ^ (d - i) := by
    intro r s
    rw [eval_eq_sum_range, hB.natDegree_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hp : cE ^ d = cE ^ i * cE ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [coeff_map, hp]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have hform : ∀ r : E, aeval r qH = cE ^ d * eval ((η - r) / cE) (B.map (aeval r).toRingHom) := by
    intro r
    rw [hqH, hG2, mul_div_cancel₀ _ hcE0]
  have hqH0 : aeval η1 qH = 0 := by
    rw [hform]
    have : (η - η1) / cE = η2 := by rw [hη]; field_simp; ring
    rw [this, hroot.eq_zero, mul_zero]
  have hint : IsIntegral M η1 := ⟨G1.map φ, hG1.map φ, by rw [← aeval_def, haev, hG1r]⟩
  have hroots : ∀ r : E, aeval r (minpoly M η1) = 0 → r = η1 := by
    intro r hr
    obtain ⟨t1, ht1⟩ := minpoly.dvd M η1 (show aeval η1 (G1.map φ) = 0 by rw [haev, hG1r])
    obtain ⟨t2, ht2⟩ := minpoly.dvd M η1 hqH0
    have e1 : aeval r G1 = 0 := by rw [← haev, ht1, _root_.map_mul, hr, zero_mul]
    have e2 : aeval r qH = 0 := by rw [ht2, _root_.map_mul, hr, zero_mul]
    rw [hform] at e2
    refine hc r ((η - r) / cE) e1 ?_ ?_
    · exact (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ hcE0)
    · rw [mul_div_cancel₀ _ hcE0]; ring
  have hCZM : CharZero M := (RingHom.charZero_iff (algebraMap M E).injective).2 hCZ
  have hsep : (minpoly M η1).Separable := (minpoly.irreducible hint).separable
  set p := (minpoly M η1).map (algebraMap M E) with hpdef
  have hp0 : p ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hnd : p.roots.Nodup := nodup_roots (hsep.map)
  have hcard : p.natDegree = Multiset.card p.roots := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have hsub : p.roots.toFinset ⊆ {η1} := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hpdef, eval_map, ← aeval_def] at hr
    rw [Finset.mem_singleton]; exact hroots r hr
  have hle : Multiset.card p.roots ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnd]
    simpa using Finset.card_le_card hsub
  have hdeg1 : (minpoly M η1).natDegree = 1 := by
    have h1 := minpoly.natDegree_pos hint
    have h2 : p.natDegree = (minpoly M η1).natDegree := natDegree_map _
    omega
  have hdeg : (minpoly M η1).degree = 1 := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg1]; rfl
  obtain ⟨m, hm⟩ := minpoly.mem_range_of_degree_eq_one M η1 hdeg
  rw [← hm]; exact m.2

def StrictHenselisationInClosure.toFractionFieldIn (S : Subalgebra k E) : S →+* fractionFieldIn S where
  toFun s := ⟨s, IntermediateField.subset_adjoin k _ s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem StrictHenselisationInClosure.aeval_map_toFractionFieldIn (S : Subalgebra k E) (P : Polynomial S) (x : E) :
    aeval x (P.map (toFractionFieldIn S)) = aeval x P := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1

theorem StrictHenselisationInClosure.exists_poly_of_mem_adjoin {F : Type u} [Field F] [Algebra F E] {η z : E}
    (hint : IsIntegral F η) (hz : z ∈ IntermediateField.adjoin F {η}) :
    ∃ R : Polynomial F, aeval η R = z := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨R, rfl⟩ := hz
  exact ⟨R, rfl⟩

theorem StrictHenselisationInClosure.aeval_eq_zero_of_minpoly_root {F : Type u} [Field F] [Algebra F E] {η η' : E}
    (h' : aeval η' (minpoly F η) = 0) {Φ : Polynomial F} (hΦ : aeval η Φ = 0) : aeval η' Φ = 0 := by
  obtain ⟨q, rfl⟩ := minpoly.dvd F η hΦ
  simp [h']

variable {V : ValuationSubring E}

set_option synthInstance.maxHeartbeats 400000 in
theorem StrictHenselisationInClosure.derivative_unit_of_conjugates_far [CharZero k] (hac : IsAlgClosed E) (S : Subalgebra k E)
    (hSn : IsIntegrallyClosed S) {η : E} (hint : IsIntegral S η)
    (hconj : ∀ η' : E, aeval η' (minpoly (fractionFieldIn S) η) = 0 → η' ≠ η → V.valuation (η - η') = 1) :
    V.valuation (aeval η (derivative (minpoly S η))) = 1 ∧
      ∀ z ∈ IntermediateField.adjoin (fractionFieldIn S) {η}, IsIntegral S z → z ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η := by
  classical
  have := hac
  have := hSn
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set K0 := fractionFieldIn S with hK0
  have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap k K0).injective
  have hSK : S ≤ K0.toSubalgebra := fun s hs => IntermediateField.subset_adjoin k _ hs
  letI : Algebra S K0 := (Subalgebra.inclusion hSK).toAlgebra
  haveI : IsScalarTower S K0 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FaithfulSMul S K0 :=
    (faithfulSMul_iff_algebraMap_injective S K0).2 (Subalgebra.inclusion_injective hSK)
  haveI : IsFractionRing S K0 := by
    refine IsFractionRing.of_field S K0 fun z => ?_
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
    rw [Algebra.adjoin_eq S] at hr hs
    refine ⟨⟨r, hr⟩, ⟨s, hs⟩, Subtype.ext ?_⟩
    rw [e, IntermediateField.coe_div]
    rfl
  have hint0 : IsIntegral K0 η := hint.tower_top
  have hK : minpoly K0 η = (minpoly S η).map (algebraMap S K0) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K0 hint
  set f := minpoly S η with hf
  set fE := f.map (algebraMap S E) with hfEdef
  have hfE : fE = (minpoly K0 η).map (algebraMap K0 E) := by
    rw [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hsep : fE.Separable := by rw [hfE]; exact (minpoly.irreducible hint0).separable.map
  have hfm : fE.Monic := (minpoly.monic hint).map _
  have hfroot : fE.IsRoot η := by
    rw [IsRoot, hfEdef, eval_map_algebraMap]; exact minpoly.aeval S η
  have hmem : η ∈ fE.roots := (mem_roots hfm.ne_zero).2 hfroot
  have hprod := (IsAlgClosed.splits fE).eq_prod_roots_of_monic hfm
  have hder : eval η (derivative fE) = ((fE.roots.erase η).map (fun a => η - a)).prod := by
    have := congrArg (fun p => eval η (derivative p)) hprod
    rw [this, eval_multiset_prod_X_sub_C_derivative hmem]
  have hnd := nodup_roots hsep
  have hD : V.valuation (eval η (derivative fE)) = 1 := by
    rw [hder, _root_.map_multiset_prod]
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨hne, ha'⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 ha
    have hra : fE.IsRoot a := (mem_roots hfm.ne_zero).1 ha'
    refine hconj a ?_ hne
    have := hra
    rw [IsRoot, hfE, eval_map_algebraMap] at this
    exact this
  have hDeq : eval η (derivative fE) = aeval η (derivative f) := by
    rw [hfEdef, derivative_map, eval_map_algebraMap]
  have hi : V.valuation (aeval η (derivative f)) = 1 := hDeq ▸ hD
  refine ⟨hi, ?_⟩
  · intro z hz hzint
    haveI hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 ({η} : Set E)) :=
      IntermediateField.adjoin.finiteDimensional hint0
    set L := IntermediateField.adjoin K0 ({η} : Set E) with hL
    let x : L := IntermediateField.AdjoinSimple.gen K0 η
    have hx : Algebra.adjoin K0 {x} = ⊤ := by
      have := (IntermediateField.adjoin.powerBasis hint0).adjoin_gen_eq_top
      rwa [IntermediateField.adjoin.powerBasis_gen hint0] at this
    let ι : L →ₐ[S] E := (IntermediateField.val L).restrictScalars S
    have hι : Function.Injective ι := (IntermediateField.val L).injective
    have hιx : ι x = η := IntermediateField.AdjoinSimple.coe_gen K0 η
    have hAx : IsIntegral S x := (isIntegral_algHom_iff ι hι).1 (by rw [hιx]; exact hint)
    have key := traceForm_dualSubmodule_adjoin S K0 hx hAx
    let z' : L := ⟨z, hz⟩
    have hz'int : IsIntegral S z' := (isIntegral_algHom_iff ι hι).1 hzint
    have hmem2 : z' ∈ (Algebra.traceForm K0 L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin S {x})) := by
      rw [LinearMap.BilinForm.mem_dualSubmodule]
      intro y hy
      rw [Submodule.mem_one]
      have hyint : IsIntegral S y := adjoin_le_integralClosure hAx hy
      have := Algebra.isIntegral_trace (R := S) (L := K0) (F := L) (hz'int.mul hyint)
      rw [Algebra.traceForm_apply]
      exact IsIntegrallyClosed.isIntegral_iff.1 this
    rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem2
    obtain ⟨w, hw, hwz⟩ := hmem2
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hw
    obtain ⟨P, rfl⟩ := hw
    refine ⟨P, derivative f, hi, ?_⟩
    have e := congrArg (fun t : L => (t : E)) hwz
    simp only [smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_inv,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
    have e1 : ((aeval x P : L) : E) = aeval η P := by
      rw [← hιx, aeval_algHom_apply]; rfl
    have e2 : ((aeval x (derivative (minpoly K0 x)) : L) : E) = aeval η (derivative f) := by
      have : ((aeval x (derivative (minpoly K0 x)) : L) : E) =
          aeval η (derivative (minpoly K0 x)) := by
        rw [← IntermediateField.AdjoinSimple.coe_gen K0 η, ← IntermediateField.coe_val,
          ← aeval_algHom_apply]
      rw [this, IntermediateField.minpoly_gen, hK, derivative_map, aeval_map_algebraMap]
    rw [e1, e2] at e
    rw [div_eq_inv_mul]
    exact e.symm

theorem StrictHenselisationInClosure.exists_separating_scalar [CharZero k] (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {η1 : E} {G1 : Polynomial S} (hG1 : G1.Monic)
    (hG1r : aeval η1 G1 = 0) (hG1d : V.valuation (aeval η1 (derivative G1)) = 1)
    (B : Polynomial (Polynomial S)) (hB : B.Monic) {η2 : E} (hη2 : η2 ∈ V) :
    ∃ c : k, c ≠ 0 ∧ ∀ r s : E, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s → r ≠ η1 →
      V.valuation ((r - η1) + algebraMap k E c * (s - η2)) = 1 := by
  classical
  have hc1 : ∀ c : k, V.valuation (algebraMap k E c) ≤ 1 := fun c => by
    by_cases h0 : c = 0
    · simp [h0]
    · exact (htriv c h0).le
  have hG1'm : (G1.map (algebraMap S E)).Monic := hG1.map _
  have hη1 : η1 ∈ V := Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic hS hG1 hG1r
  have hr1 : ∀ r, aeval r G1 = 0 → r ≠ η1 → V.valuation (r - η1) = 1 := by
    intro r hr hne
    rw [Valuation.map_sub_swap]
    refine Foliation.Curves.LocalToGlobal.valuation_sub_eq_one_of_isRoot_of_ne V _ (Foliation.Curves.LocalToGlobal.coeff_map_algebraMap_mem_valuationSubring hS G1) hη1 (Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic hS hG1 hr) ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero G1 η1).2 hG1r)
      ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero G1 r).2 hr) ?_ (Ne.symm hne)
    rw [derivative_map, eval_map_algebraMap]; exact hG1d
  have hs1 : ∀ r s : E, r ∈ V → (B.map (aeval r).toRingHom).IsRoot s → s ∈ V := by
    intro r s hr hs
    exact Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V _ (hB.map _) (fun i => by
      rw [coeff_map]; exact Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hr _) hs
  have hsub : ∀ r s : E, V.valuation (r - η1) = 1 → s ∈ V →
      {c : k | V.valuation ((r - η1) + algebraMap k E c * (s - η2)) < 1}.Subsingleton := by
    intro r s hr hs c hc c' hc'
    by_contra hne
    have hd1 : V.valuation (s - η2) ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (sub_mem hs hη2)
    rcases lt_or_eq_of_le hd1 with hlt | heq
    · have hcs : V.valuation (algebraMap k E c * (s - η2)) < 1 := by
        rw [_root_.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc1 c)) hlt
      have := Valuation.map_add_eq_of_lt_left V.valuation (x := r - η1) (y := algebraMap k E c * (s - η2)) (by rw [hr]; exact hcs)
      rw [hr] at this
      exact absurd hc (by rw [Set.mem_ofPred_eq, this]; exact lt_irrefl 1)
    · have hd : V.valuation ((algebraMap k E c - algebraMap k E c') * (s - η2)) < 1 := by
        have e : (algebraMap k E c - algebraMap k E c') * (s - η2) =
            ((r - η1) + algebraMap k E c * (s - η2)) - ((r - η1) + algebraMap k E c' * (s - η2)) := by ring
        rw [e]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hc')
      rw [_root_.map_mul, heq, mul_one, ← _root_.map_sub, htriv _ (sub_ne_zero.2 hne)] at hd
      exact lt_irrefl _ hd
  set Bad : Set k := {c | ∃ r ∈ (G1.map (algebraMap S E)).roots,
    ∃ s ∈ (B.map (aeval r).toRingHom).roots, V.valuation (r - η1) = 1 ∧ s ∈ V ∧
      V.valuation ((r - η1) + algebraMap k E c * (s - η2)) < 1}
  have hfin : Bad.Finite := by
    have hsub' : Bad ⊆ ⋃ r ∈ ((G1.map (algebraMap S E)).roots.toFinset : Set E),
        ⋃ s ∈ ((B.map (aeval r).toRingHom).roots.toFinset : Set E),
          {c : k | V.valuation (r - η1) = 1 ∧ s ∈ V ∧
            V.valuation ((r - η1) + algebraMap k E c * (s - η2)) < 1} := by
      rintro c ⟨r, hr, s, hs, h1, h2, h3⟩
      exact Set.mem_iUnion₂.2 ⟨r, by simpa using hr, Set.mem_iUnion₂.2 ⟨s, by simpa using hs, h1, h2, h3⟩⟩
    refine Set.Finite.subset ?_ hsub'
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun r _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun s _ => ?_
    by_cases h : V.valuation (r - η1) = 1 ∧ s ∈ V
    · exact (hsub r s h.1 h.2).finite.subset (fun c hc => hc.2.2)
    · exact Set.finite_empty.subset (fun c hc => h ⟨hc.1, hc.2.1⟩)
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨c, hc⟩ := (hfin.union (Set.finite_singleton (0 : k))).infinite_compl.nonempty
  have hc0 : c ≠ 0 := fun h0 => hc (Or.inr h0)
  refine ⟨c, hc0, fun r s hr hs hne => ?_⟩
  have hrn := hr1 r hr hne
  have hrV : r ∈ V := Foliation.Curves.LocalToGlobal.mem_valuationSubring_of_aeval_eq_zero_of_monic hS hG1 hr
  have hsV := hs1 r s hrV hs
  refine le_antisymm ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (add_mem (sub_mem hrV hη1)
    (mul_mem ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).1 (hc1 c)) (sub_mem hsV hη2)))) (not_lt.1 fun hlt => hc (Or.inl ?_))
  exact ⟨r, (mem_roots hG1'm.ne_zero).2 ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero G1 r).2 hr), s,
    (mem_roots (hB.map _).ne_zero).2 hs, hrn, hsV, hlt⟩

theorem StrictHenselisationInClosure.conjugates_far_of_separating_scalar (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) {η1 η2 : E} {G1 : Polynomial S}
    (hG1r : aeval η1 G1 = 0) (hη1 : η1 ∈ V)
    (B : Polynomial (Polynomial S)) (hB : B.Monic)
    (hroot : (B.map (aeval η1).toRingHom).IsRoot η2)
    (hd : V.valuation ((B.map (aeval η1).toRingHom).derivative.eval η2) = 1) (hη2 : η2 ∈ V)
    (c : k) (hc0 : c ≠ 0)
    (hc : ∀ r s : E, aeval r G1 = 0 → (B.map (aeval r).toRingHom).IsRoot s → r ≠ η1 →
      V.valuation ((r - η1) + algebraMap k E c * (s - η2)) = 1)
    (hint : IsIntegral (fractionFieldIn S) (η1 + algebraMap k E c * η2))
    (hm1 : η1 ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2})
    (hm2 : η2 ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2}) :
    ∀ η' : E, aeval η' (minpoly (fractionFieldIn S) (η1 + algebraMap k E c * η2)) = 0 →
      η' ≠ η1 + algebraMap k E c * η2 → V.valuation ((η1 + algebraMap k E c * η2) - η') = 1 := by
  intro η' h' hne
  obtain ⟨R1, hR1⟩ := exists_poly_of_mem_adjoin hint hm1
  obtain ⟨R2, hR2⟩ := exists_poly_of_mem_adjoin hint hm2
  have hcK : algebraMap (fractionFieldIn S) E (algebraMap k (fractionFieldIn S) c) = algebraMap k E c :=
    (IsScalarTower.algebraMap_apply k (fractionFieldIn S) E c).symm
  have hr : aeval (aeval η' R1) G1 = 0 := by
    have := aeval_eq_zero_of_minpoly_root h' (Φ := (G1.map (toFractionFieldIn S)).comp R1)
      (by rw [aeval_comp, hR1, aeval_map_toFractionFieldIn, hG1r])
    rwa [aeval_comp, aeval_map_toFractionFieldIn] at this
  have hrs : η' = aeval η' R1 + algebraMap k E c * aeval η' R2 := by
    have := aeval_eq_zero_of_minpoly_root h' (Φ := X - R1 - C (algebraMap k (fractionFieldIn S) c) * R2)
      (by simp only [_root_.map_sub, _root_.map_mul, aeval_X, aeval_C, hR1, hR2, hcK]; ring)
    simp only [_root_.map_sub, _root_.map_mul, aeval_X, aeval_C, hcK] at this
    linear_combination this
  set ψ : Polynomial S →+* Polynomial (fractionFieldIn S) :=
    (Polynomial.compRingHom R1).comp (mapRingHom (toFractionFieldIn S)) with hψdef
  have hψ0 : ∀ (x : E) (P : Polynomial S), aeval x (ψ P) = aeval (aeval x R1) P := by
    intro x P
    simp only [hψdef, RingHom.comp_apply, coe_mapRingHom, Polynomial.coe_compRingHom_apply]
    rw [aeval_comp, aeval_map_toFractionFieldIn]
  have hψ : ∀ x : E, (aeval x).toRingHom.comp ψ = (aeval (aeval x R1)).toRingHom :=
    fun x => RingHom.ext (hψ0 x)
  have key3 : ∀ x : E, aeval x (B.eval₂ ψ R2) =
      eval (aeval x R2) (B.map (aeval (aeval x R1)).toRingHom) := by
    intro x
    have := Polynomial.hom_eval₂ B ψ (aeval x).toRingHom R2
    rw [hψ x] at this
    rw [eval_map]; exact this
  have hsr : (B.map (aeval (aeval η' R1)).toRingHom).IsRoot (aeval η' R2) := by
    have h0 : aeval (η1 + algebraMap k E c * η2) (B.eval₂ ψ R2) = 0 := by
      rw [key3, hR1, hR2]; exact hroot
    have := aeval_eq_zero_of_minpoly_root h' h0
    rwa [key3] at this
  by_cases hr1 : aeval η' R1 = η1
  · have hs : (B.map (aeval η1).toRingHom).IsRoot (aeval η' R2) := by rw [← hr1]; exact hsr
    have hsne : η2 ≠ aeval η' R2 := by intro h; apply hne; rw [hrs, hr1, h]
    have hcoef : ∀ i, (B.map (aeval η1).toRingHom).coeff i ∈ V := fun i => by
      rw [coeff_map]; exact Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hη1 _
    have hsV : aeval η' R2 ∈ V := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V _ (hB.map _) hcoef hs
    have hs2 := Foliation.Curves.LocalToGlobal.valuation_sub_eq_one_of_isRoot_of_ne V _ hcoef hη2 hsV hroot hs hd hsne
    have e : (η1 + algebraMap k E c * η2) - η' = algebraMap k E c * (η2 - aeval η' R2) := by
      linear_combination -hrs - hr1
    rw [e, _root_.map_mul, htriv c hc0, hs2, one_mul]
  · have e : (η1 + algebraMap k E c * η2) - η' =
        -((aeval η' R1 - η1) + algebraMap k E c * (aeval η' R2 - η2)) := by linear_combination -hrs
    rw [e, Valuation.map_neg]
    exact hc _ _ hr hsr hr1

theorem StrictHenselisationInClosure.exists_isHenselRoot_add_mul [CharZero k] (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) {η1 η2 : E} (h1 : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η1)
    (B : Polynomial (Polynomial S)) (hB : B.Monic) (hroot : (B.map (aeval η1).toRingHom).IsRoot η2)
    (hd : V.valuation ((B.map (aeval η1).toRingHom).derivative.eval η2) = 1) :
    ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ η1 ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ η2 ∈ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ ∃ c : k, η = η1 + algebraMap k E c * η2 := by
  have hη1 : η1 ∈ V := h1.mem hS
  set G1 := minpoly S η1 with hG1def
  have hG1 : G1.Monic := minpoly.monic h1.1
  have hG1r : aeval η1 G1 = 0 := minpoly.aeval S η1
  have hcoef : ∀ i, (B.map (aeval η1).toRingHom).coeff i ∈ V := fun i => by
    rw [coeff_map]; exact Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hS hη1 _
  have hη2 : η2 ∈ V := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V _ (hB.map _) hcoef hroot
  obtain ⟨c, hc0, hc⟩ := exists_separating_scalar htriv hS hG1 hG1r h1.2 B hB hη2
  have hcc : V.valuation (algebraMap k E c) = 1 := htriv c hc0
  have hm1 : η1 ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2} :=
    mem_adjoin_add_mul_of_separating hac S hG1 hG1r B hB hroot c hc0 (fun r s hr hs hrs => by
      by_contra hne
      have := hc r s hr hs hne
      have e : (r - η1) + algebraMap k E c * (s - η2) = 0 := by linear_combination hrs
      rw [e, _root_.map_zero] at this
      exact zero_ne_one this)
  have hne0 : algebraMap k E c ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hcc
  have hm2 : η2 ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2} := by
    have hc' : algebraMap k E c ∈ IntermediateField.adjoin (fractionFieldIn S) {η1 + algebraMap k E c * η2} := by
      rw [IsScalarTower.algebraMap_apply k (fractionFieldIn S) E c]
      exact IntermediateField.algebraMap_mem _ _
    have hηm := IntermediateField.mem_adjoin_simple_self (fractionFieldIn S) (η1 + algebraMap k E c * η2)
    have e : η2 = ((η1 + algebraMap k E c * η2) - η1) / algebraMap k E c := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hne0]
    have := div_mem (sub_mem hηm hm1) hc'
    rwa [← e] at this
  have hint1 : IsIntegral S η1 := h1.1
  have hint2 : IsIntegral S η2 := by
    set A := integralClosure S E
    have hη1A : η1 ∈ A := hint1
    have hl : B.map (aeval η1).toRingHom ∈ lifts (algebraMap A E) := by
      refine (lifts_iff_coeff_lifts _).2 fun n => ?_
      refine ⟨⟨aeval η1 (B.coeff n), ?_⟩, by rw [coeff_map]; rfl⟩
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hη1A)
        (aeval_mem_adjoin_singleton S η1)
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hB.map _)
    have hA : IsIntegral A η2 := ⟨q, hqm, by rw [← eval_map, hq]; exact hroot⟩
    letI : CommRing S := S.toCommRing
    letI : CommRing A := A.toCommRing
    letI aRC : Algebra S A := A.algebra
    letI aCF : Algebra A E := A.toAlgebra
    letI aRF : Algebra S E := S.toAlgebra
    letI : @IsScalarTower S A E aRC.toSMul aCF.toSMul aRF.toSMul :=
      @IsScalarTower.of_algebraMap_eq S A E S.toCommSemiring A.toCommSemiring
        inferInstance aRC aCF aRF (fun _ => rfl)
    letI : Algebra.IsIntegral S A := integralClosure.algebraIsIntegral
    exact isIntegral_trans (R := S) _ hA
  have hcS : IsIntegral S (algebraMap k E c) := by
    rw [IsScalarTower.algebraMap_apply k S E c]; exact isIntegral_algebraMap
  have hint : IsIntegral S (η1 + algebraMap k E c * η2) := hint1.add (hcS.mul hint2)
  have hintK : IsIntegral (fractionFieldIn S) (η1 + algebraMap k E c * η2) :=
    ⟨(minpoly S _).map (toFractionFieldIn S), (minpoly.monic hint).map _, by
      rw [← aeval_def, aeval_map_toFractionFieldIn, minpoly.aeval]⟩
  have hconj := conjugates_far_of_separating_scalar htriv hS hG1r hη1 B hB hroot hd hη2 c hc0 hc hintK hm1 hm2
  obtain ⟨hd2, hd3⟩ := derivative_unit_of_conjugates_far (V := V) hac S hSn hint (fun η' h1' h2' => hconj η' h1' h2')
  exact ⟨_, ⟨hint, hd2⟩, hd3 η1 hm1 hint1, hd3 η2 hm2 hint2, c, rfl⟩

theorem StrictHenselisationInClosure.exists_isHenselRoot_merge [CharZero k] (hac : IsAlgClosed E) (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    {S : Subalgebra k E} (hS : ∀ s ∈ S, s ∈ V) (hSn : IsIntegrallyClosed S) {η1 η2 : E}
    (h1 : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η1) (h2 : Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η2) :
    ∃ η, Foliation.Curves.LocalToGlobal.IsIntegralWithUnitMinpolyDerivative V S η ∧ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η1 ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η2 ≤ Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra V S η ∧
      ∃ c : k, η = η1 + algebraMap k E c * η2 := by
  have hc : (aeval η1).toRingHom.comp (C : S →+* Polynomial S) = algebraMap S E :=
    RingHom.ext fun s => by simp
  have hmap : ((minpoly S η2).map C).map (aeval η1).toRingHom = (minpoly S η2).map (algebraMap S E) := by
    rw [Polynomial.map_map, hc]
  obtain ⟨η, hη, hm1, hm2, hcη⟩ := exists_isHenselRoot_add_mul hac htriv hS hSn h1 ((minpoly S η2).map C)
    ((minpoly.monic h2.1).map C)
    (by rw [hmap, IsRoot, eval_map_algebraMap]; exact minpoly.aeval S η2)
    (by rw [hmap, derivative_map, eval_map_algebraMap]; exact h2.2)
  exact ⟨η, hη, Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hm1, Foliation.Curves.LocalToGlobal.unitDenominatorSubalgebra_le hm2, hcη⟩

end Foliation.Curves.LocalToGlobal
