import Foliation.AllRanks.Global.Stages.InitialStageSystem
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.AllRanks.Global.Stages.ZigzagInvariants
import Foliation.AllRanks.Global.Stages.PresentationDatum

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

section rings

theorem isScalarTower_of_tower_module (R S T M : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower S T M]
    [Module R M] [IsScalarTower R T M] : IsScalarTower R S M := by
  refine ⟨fun r f m => ?_⟩
  calc (r • f) • m = (algebraMap S T (r • f)) • m := (algebraMap_smul T _ m).symm
    _ = (r • algebraMap S T f) • m := by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S T, Algebra.smul_def]
    _ = r • (algebraMap S T f • m) := smul_assoc _ _ _
    _ = r • f • m := by rw [algebraMap_smul]

theorem derivation_ext_of_formallyEtale {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower S T M]
    [Module R M] [IsScalarTower R T M] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, D'.compAlgebraMap S = D := by
  have := isScalarTower_of_tower_module R S T M
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  let l : Ω[T⁄R] →ₗ[T] M :=
    (LinearMap.liftBaseChange T D.liftKaehlerDifferential) ∘ₗ e.symm.toLinearMap
  refine ⟨l.compDer (KaehlerDifferential.D R T), ?_⟩
  ext c
  simp [l, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_eq_zero_of_formallyUnramified {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [Algebra.FormallyUnramified S T] (D : Derivation R T T) (hD : ∀ s, D (algebraMap S T s) = 0) :
    D = 0 := by
  let D' : Derivation S T T :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun s t => by
        simp [Algebra.smul_def, D.leibniz, hD]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext t
  have h1 := D'.liftKaehlerDifferential_comp_D t
  rw [Subsingleton.elim (KaehlerDifferential.D S T t) 0, map_zero] at h1
  exact h1.symm

end rings

section field

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def fractionIntermediateField (S : Subalgebra k E) : IntermediateField k E where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by field_simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by field_simp⟩
  algebraMap_mem' c := ⟨algebraMap k E c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem mem_fractionIntermediateField {S : Subalgebra k E} {x : E} : x ∈ fractionIntermediateField S ↔ ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b := Iff.rfl

theorem coeff_eq_zero_of_independent_over_field {A : Subalgebra k E} {ρ : ℕ} (δ : Fin ρ → IntDerivation A)
    (hind : ∀ c : Fin ρ → A, (∀ x, ∑ a, c a * δ a x = 0) → c = 0)
    (w : Fin ρ → E) (hw : ∀ y : A, ∑ a, w a * ((δ a y : A) : E) = 0) : w = 0 := by
  classical
  have hAL : ∀ y : A, ((y : A) : E) ∈ fractionIntermediateField A := fun y => ⟨y, y.2, 1, A.one_mem, one_ne_zero, by simp⟩
  let v : A → (Fin ρ → fractionIntermediateField A) := fun y a => ⟨((δ a y : A) : E), hAL _⟩
  let U := Submodule.span (fractionIntermediateField A) (Set.range v)
  have hU : U = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfU⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
    let c : Fin ρ → fractionIntermediateField A := fun a => f (fun j => if a = j then 1 else 0)
    have hfz : ∀ z : Fin ρ → fractionIntermediateField A, f z = ∑ a, c a * z a := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ z]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hcm : ∀ a, ∃ n ∈ A, ∃ d ∈ A, d ≠ 0 ∧ ((c a : fractionIntermediateField A) : E) = n / d := fun a => (c a).2
    choose n hn d hd hd0 hnd using hcm
    have hD0 : (∏ a, d a) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun a _ => hd0 a)
    have hcD : ∀ a, ((c a : fractionIntermediateField A) : E) * ∏ b, d b ∈ A := by
      intro a
      rw [hnd a, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      have : n a / d a * (d a * ∏ b ∈ Finset.univ.erase a, d b) = n a * ∏ b ∈ Finset.univ.erase a, d b := by
        field_simp [hd0 a]
      rw [this]
      exact A.mul_mem (hn a) (Subalgebra.prod_mem _ (fun b _ => hd b))
    let c' : Fin ρ → A := fun a => ⟨((c a : fractionIntermediateField A) : E) * ∏ b, d b, hcD a⟩
    have hc' := hind c' (fun x => by
      have h1 : f (v x) = 0 := hfU (Submodule.subset_span ⟨x, rfl⟩)
      rw [hfz] at h1
      have h2 : ((∑ a, c a * v x a : fractionIntermediateField A) : E) = 0 := by rw [h1]; rfl
      rw [Subtype.ext_iff, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      show ∑ a, ((c a : fractionIntermediateField A) : E) * (∏ b, d b) * ((δ a x : A) : E) = 0
      have h3 : ∑ a, ((c a : fractionIntermediateField A) : E) * ((δ a x : A) : E) = 0 := by
        rw [← h2]; push_cast; rfl
      calc ∑ a, ((c a : fractionIntermediateField A) : E) * (∏ b, d b) * ((δ a x : A) : E)
          = (∏ b, d b) * ∑ a, ((c a : fractionIntermediateField A) : E) * ((δ a x : A) : E) := by
            rw [Finset.mul_sum]; congr 1; funext a; ring
        _ = 0 := by rw [h3, mul_zero])
    apply hf0
    have hc0 : c = 0 := by
      funext a
      have := congrFun hc' a
      have h4 : ((c a : fractionIntermediateField A) : E) * ∏ b, d b = 0 := congrArg Subtype.val this
      have h5 : ((c a : fractionIntermediateField A) : E) = 0 := (mul_eq_zero.1 h4).resolve_right hD0
      exact Subtype.ext h5
    apply LinearMap.ext
    intro z
    rw [hfz z]
    simp [hc0]
  have key : ∀ z : Fin ρ → fractionIntermediateField A, z ∈ U → ∑ b, w b * ((z b : fractionIntermediateField A) : E) = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨y, rfl⟩; exact hw y
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, IntermediateField.coe_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro r x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
      calc ∑ b, w b * ((r : E) * ((x b : fractionIntermediateField A) : E)) = (r : E) * ∑ b, w b * ((x b : fractionIntermediateField A) : E) := by
            rw [Finset.mul_sum]; congr 1; funext b; ring
        _ = 0 := by rw [hx, mul_zero]
  funext a
  have hmem : (fun j => if j = a then (1 : fractionIntermediateField A) else 0) ∈ U := hU ▸ Submodule.mem_top
  have := key _ hmem
  have h : ∀ b, ((if b = a then (1 : fractionIntermediateField A) else 0 : fractionIntermediateField A) : E) = if b = a then 1 else 0 := fun b => by
    split_ifs <;> simp
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this

theorem derivation_finsetSum_apply_int {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℤ A M) (x : A) : (∑ c ∈ s, D c) x = ∑ c ∈ s, D c x := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem trivialPair_of_etale [CharZero k] {A T : Subalgebra k E} (hAT : A ≤ T)
    (het : @Algebra.Etale A T _ _ (Subalgebra.inclusion hAT).toRingHom.toAlgebra) (hT : T.FG)
    {ρ : ℕ} (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A)
    (hbrk : ∀ a a' x, δ a (δ a' x) - δ a' (δ a x) = ∑ c, cT a a' c * δ c x)
    (hlog : ∀ a, ∀ x ∈ pi, δ a x ∈ pi)
    (hind : ∀ c : Fin ρ → A, (∀ x, ∑ a, c a * δ a x = 0) → c = 0) :
    letI := (Subalgebra.inclusion hAT).toRingHom.toAlgebra
    ∃ δ₂ : Fin ρ → IntDerivation T, (∀ a x, δ₂ a (algebraMap A T x) = algebraMap A T (δ a x)) ∧
      IsLogDerivationPair δ₂ (fun a a' c => algebraMap A T (cT a a' c)) (pi.map (algebraMap A T)) (Fin.elim0 : Fin 0 → T) := by
  letI := (Subalgebra.inclusion hAT).toRingHom.toAlgebra
  haveI := het
  have hex : ∀ a, ∃ D' : Derivation ℤ T T, D'.compAlgebraMap A = (Algebra.linearMap A T).compDer (δ a) :=
    fun a => derivation_ext_of_formallyEtale (R := ℤ) (S := A) (T := T) (M := T) ((Algebra.linearMap A T).compDer (δ a))
  choose δ₂ hδ₂ using hex
  have hext : ∀ a x, δ₂ a (algebraMap A T x) = algebraMap A T (δ a x) := fun a x => by
    have := congrArg (fun D : Derivation ℤ A T => D x) (hδ₂ a)
    simpa using this
  refine ⟨δ₂, hext, ?_⟩
  haveI : Algebra.FiniteType k T := (Subalgebra.fg_iff_finiteType T).1 hT
  refine
    { isDomain_source := inferInstance
      isDomain_target := inferInstance
      isNoetherianRing_source := Algebra.FiniteType.isNoetherianRing k T
      natCast_isUnit := ?_
      injective_algebraMap := fun x y h => h
      isAlgebraic := ?_
      adjoin_eq_top := ?_
      lie_eq_sum := ?_
      logarithmic := ?_
      linearIndependent := ?_ }
  · intro m hm
    have : ((m : ℕ) : T) = algebraMap k T (m : k) := by simp
    rw [this]
    exact (IsUnit.mk0 (m : k) (Nat.cast_ne_zero.2 hm)).map (algebraMap k T)
  · exact ⟨fun x => ⟨Polynomial.X - Polynomial.C x, Polynomial.X_sub_C_ne_zero x, by simp⟩⟩
  · rw [Set.range_eq_empty, Algebra.adjoin_empty]
    exact eq_top_iff.2 fun x _ => Algebra.mem_bot.2 ⟨x, rfl⟩
  · intro a a' x
    let Dd : Derivation ℤ T T := ⁅δ₂ a, δ₂ a'⁆ - ∑ c, algebraMap A T (cT a a' c) • δ₂ c
    have hDd : ∀ z, Dd z = δ₂ a (δ₂ a' z) - δ₂ a' (δ₂ a z) - ∑ c, algebraMap A T (cT a a' c) * δ₂ c z := by
      intro z
      simp only [Dd, Derivation.sub_apply, Derivation.commutator_apply, derivation_finsetSum_apply_int, Derivation.smul_apply,
        smul_eq_mul]
    have h0 : Dd = 0 := derivation_eq_zero_of_formallyUnramified (S := A) Dd (fun s => by
      rw [hDd, hext, hext, hext, hext]
      simp only [hext, ← map_mul, ← map_sum, ← map_sub, hbrk, sub_self, map_zero])
    have := hDd x
    rw [h0, Derivation.zero_apply] at this
    exact (sub_eq_zero.1 this.symm)
  · intro a x hx
    refine Submodule.span_induction (p := fun x _ => δ₂ a x ∈ pi.map (algebraMap A T)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, hp, rfl⟩
      rw [hext]; exact Ideal.mem_map_of_mem _ (hlog a p hp)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro r x hxm hx
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)
  · intro c hc
    have hw := coeff_eq_zero_of_independent_over_field δ hind (fun a => ((c a : T) : E)) (fun y => by
      have h1 := congrArg Subtype.val (hc (algebraMap A T y))
      simp only [hext] at h1
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1)
    funext a
    exact Subtype.ext (congrFun hw a)

end field

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem initialStageEtalePrimeFinished_of_etalePairsZigzagConnected (Good : CoverGoodness k E) (hEt : EtalePairsZigzagConnected.{u}) : InitialStageEtalePrimeFinished Good := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP (c : CS.ι) q hq hker hQ0ex
  obtain ⟨Q0, hQ0, hEtQ, hqQ⟩ := hQ0ex
  letI := algebraOfLe (P.base_le c)
  obtain ⟨-, g, hgB, hgQ, hAT, het⟩ := hEtQ
  have hg0 : g ≠ 0 := fun h0 => hgQ (h0 ▸ zero_mem_idealSet Q0)
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hBfg : (CS.chart c).FG := (hcp c).2.2.2.2.2.2.1.1
  have hBT : CS.chart c ≤ awayE (CS.chart c) g := subalgebra_le_awayE _ _
  have hBTet := isEtaleOver_awayE (CS.chart c) g hgB hg0
  have hTfg : (awayE (CS.chart c) g).FG := fg_of_isEtaleOver hBfg hBTet
  have hPair := (hP c).1
  obtain ⟨δ₂, hδ₂, hPair₂⟩ := trivialPair_of_etale (k := k) hAT het hTfg (P.δ c) (P.structConst c) (P.logIdeal c) hPair.lie_eq_sum hPair.logarithmic
    hPair.linearIndependent
  letI iAT : Algebra (CS.admissibleCover c) (awayE (CS.chart c) g) := (Subalgebra.inclusion hAT).toRingHom.toAlgebra
  letI iBT : Algebra (CS.chart c) (awayE (CS.chart c) g) := (Subalgebra.inclusion hBT).toRingHom.toAlgebra
  haveI hBTe : Algebra.Etale (CS.chart c) (awayE (CS.chart c) g) := hBTet.2
  haveI hloc : IsLocalization.Away (⟨g, hgB⟩ : CS.chart c) (awayE (CS.chart c) g) :=
    awayE_isLocalization_away _ g hgB hg0
  have hdisj : Disjoint (Submonoid.powers (⟨g, hgB⟩ : CS.chart c) : Set (CS.chart c)) (Q0 : Set (CS.chart c)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ hm
    exact hgQ ⟨_, hQ0.mem_of_pow_mem m hm, rfl⟩
  haveI hy : (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ Q0 hQ0 hdisj
  have hyc : (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g))).comap (algebraMap (CS.chart c) (awayE (CS.chart c) g)) = Q0 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) _ hQ0 hdisj
  obtain ⟨⟨D0₂, hD0₂⟩, -⟩ := presentationIsDatum.{u} δ₂ _ _ _ hPair₂
  have Z := hEt (A := CS.admissibleCover c) (B := CS.chart c) (A₂ := awayE (CS.chart c) g) (B₂ := awayE (CS.chart c) g)
    (P.δ c) (P.structConst c) (P.logIdeal c) (P.generators c) δ₂ (Fin.elim0 : Fin 0 → awayE (CS.chart c) g) hPair hPair₂ het hBTe
    (fun x => rfl) hδ₂ (P.polyAction c) D0₂ (hP c).2.1 hD0₂ (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g)))
  have hC := zigzagPreservesInvariants.{u, u} _ _ Z
  have hqD : PointedDatum.pointIdeal (presentationPointedDatum (P.structConst c) (P.polyAction c) (P.generators c)
      ((algebraMap (awayE (CS.chart c) g) (Localization.AtPrime (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g))))).comp
        (algebraMap (CS.chart c) (awayE (CS.chart c) g)))) = q := by
    ext (f : MvPolynomial (Fin n) (CS.admissibleCover c))
    have hm : (IsLocalRing.maximalIdeal (Localization.AtPrime (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g))))).comap
        (algebraMap (awayE (CS.chart c) g) _) = Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g)) :=
      Localization.AtPrime.under_maximalIdeal
    show (algebraMap (awayE (CS.chart c) g) (Localization.AtPrime (Q0.map (algebraMap (CS.chart c) (awayE (CS.chart c) g)))))
      (algebraMap (CS.chart c) (awayE (CS.chart c) g) (MvPolynomial.aeval (P.generators c) f)) ∈ IsLocalRing.maximalIdeal _ ↔ f ∈ q
    rw [← Ideal.mem_comap, hm, ← Ideal.mem_comap, hyc, ← coe_mem_idealSet_iff Q0]
    exact (hqQ f).symm
  rw [hqD] at hC
  exact ((finishedValueLtUnfinished.{u}).1 _ _ _ _ hC.1).2 (List.nil_prefix)

end Foliation.AllRanks.Global.Stages
