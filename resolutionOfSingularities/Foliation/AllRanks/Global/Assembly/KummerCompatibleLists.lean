import Mathlib
import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements
import Foliation.AllRanks.Global.KummerCharts.KummerChartChangeOfTrivialization

open Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Statement.RationalCharts Foliation.AllRanks.Global.KummerCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

section Z1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChart_fraction_of_isAlgebraic (K : IntermediateField k E) (B : Subalgebra k E) (hBK : ∀ b ∈ B, b ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) (hKE : Algebra.IsAlgebraic K E) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    ∀ x ∈ kummerField K G m h e, ∃ a ∈ kummerChart K B G m h e, ∃ b ∈ kummerChart K B G m h e, b ≠ 0 ∧ x = a / b := by
  intro x hx
  obtain ⟨d, hdA, hd0, hdx⟩ := exists_isIntegral_mul_of_isAlgebraic K B hBK hfrac (hKE.isAlgebraic x)
  have hdC := le_kummerChart K B G m h e hBK hdA
  refine ⟨d * x, ⟨hdx, ?_⟩, d, hdC, hd0, by field_simp⟩
  show d * x ∈ kummerField K G m h e
  exact mul_mem (hdC.2 : d ∈ kummerField K G m h e) hx

theorem kummerChart_ext_finEtale_of_isAlgebraic [CharZero k] (K : IntermediateField k E) (B : Subalgebra k E)
    (hBK : ∀ b ∈ B, b ∈ K) (hfrac : ∀ x ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b)
    (hKE : Algebra.IsAlgebraic K E) {r' t t2 : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (h2 : Fin t2 → E) (e2 : Fin t2 → ℕ)
    (S : Set E) (hS : S.Finite)
    (hroots : kummerRoots G m h2 e2 = kummerRoots G m h e ∪ S)
    (hSu : ∀ x ∈ S, ∃ n, 0 < n ∧ ∃ u ∈ B, u⁻¹ ∈ B ∧ u ≠ 0 ∧ x ^ n = u) :
    ∃ hle : kummerChart K B G m h e ≤ kummerChart K B G m h2 e2, IsFiniteEtaleOver hle := by
  classical
  set R := kummerChart K B G m h e with hRdef
  haveI hRic : IsIntegrallyClosed R := kummerChart_isIntegrallyClosed K B G m h e
  have hAR : B ≤ R := le_kummerChart K B G m h e hBK
  have hcore := etale_adjoin_roots_of_isUnit (R := R) (L := E) Subtype.val_injective (isUnit_natCast_subalgebra R) hS.toFinset
    (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨n, hn, u, huA, huiA, hu0, hxu⟩ := hSu x hx
      refine ⟨n, hn, ⟨u, hAR huA⟩, ?_, hxu⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨u⁻¹, hAR huiA⟩, Subtype.ext ?_⟩
      show u * u⁻¹ = 1
      exact mul_inv_cancel₀ hu0)
  rw [Set.Finite.coe_toFinset] at hcore
  obtain ⟨het, hic⟩ := hcore
  set T := Algebra.adjoin R S with hTdef
  have hSint : ∀ x ∈ S, IsIntegral B x := by
    intro x hx
    obtain ⟨n, hn, u, huA, -, -, hxu⟩ := hSu x hx
    exact isIntegral_of_pow_eq_algebraMap (R := B) hn (c := ⟨u, huA⟩) hxu
  have hF12 : ∀ x ∈ kummerField K G m h e, x ∈ kummerField K G m h2 e2 :=
    kummerField_mono K G m h e h2 e2 (by rw [hroots]; exact Set.subset_union_left)
  let C2R : Subalgebra R E :=
    { toSubsemiring := (kummerChart K B G m h2 e2).toSubsemiring
      algebraMap_mem' := by
        intro r
        exact ⟨isIntegral_trans_subalgebra B R (fun c hc => hc.1) isIntegral_algebraMap, hF12 _ r.2.2⟩ }
  have hTC : T ≤ C2R := by
    rw [hTdef, Algebra.adjoin_le_iff]
    intro x hx
    refine ⟨hSint x hx, ?_⟩
    show x ∈ kummerField K G m h2 e2
    exact kummerRoots_subset_kummerField K G m h2 e2 (by rw [hroots]; exact Or.inr hx)
  have hRT : ∀ y ∈ R, y ∈ T := fun y hy => T.algebraMap_mem (⟨y, hy⟩ : R)
  have hCT : ∀ x ∈ kummerChart K B G m h2 e2, x ∈ T := by
    intro x hx
    have hxR : IsIntegral R x := isIntegral_mono_subalgebra hAR hx.1
    letI aRT : Algebra R T := T.algebra
    letI aTE : Algebra T E := T.toAlgebra
    let aRE : Algebra R E := R.toAlgebra
    letI : @IsScalarTower R T E aRT.toSMul aTE.toSMul aRE.toSMul :=
      @IsScalarTower.of_algebraMap_eq R T E R.toCommSemiring T.toCommSemiring inferInstance
        aRT aTE aRE (fun _ => rfl)
    refine (isIntegrallyClosed_subalgebra_iff T).1 hic x hxR.tower_top ?_
    refine mem_fracSubfield_of_mem_kummerField K G m h2 e2 T.toSubring ?_ ?_ x hx.2
    · intro c hc
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac c hc
      exact ⟨a, hRT a (hAR ha), b, hRT b (hAR hb), hb0, rfl⟩
    · rw [hroots]
      rintro y (hy | hy)
      · obtain ⟨a, ha, b, hb, hb0, rfl⟩ :=
          kummerChart_fraction_of_isAlgebraic K B hBK hfrac hKE G m h e y (kummerRoots_subset_kummerField K G m h e hy)
        exact ⟨a, hRT a ha, b, hRT b hb, hb0, rfl⟩
      · exact ⟨y, Algebra.subset_adjoin hy, 1, T.one_mem, one_ne_zero, (div_one y).symm⟩
  have hle : R ≤ kummerChart K B G m h2 e2 := fun y hy => hTC (hRT y hy)
  haveI : Algebra.IsIntegral R T := Algebra.IsIntegral.adjoin (fun x hx => isIntegral_mono_subalgebra hAR (hSint x hx))
  haveI : Algebra.FiniteType R T := inferInstance
  have hfin : Module.Finite R T := Algebra.IsIntegral.finite
  exact ⟨hle, isFiniteEtaleOver_of_forall_mem_iff hle T (fun x => ⟨fun hx => hTC hx, fun hx => hCT x hx⟩) hfin het⟩

theorem kummerField_sup_eq_quotient [IsAlgClosed E] (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h1 h2 : Fin t → E) (e : Fin t → ℕ) (he : ∀ a, 0 < e a) (h10 : ∀ a, h1 a ≠ 0) (h20 : ∀ a, h2 a ≠ 0) :
    kummerField K G m h1 e ⊔ kummerField K G m h2 e =
      kummerField K G m (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) := by
  have hw : ∀ a, ∃ w : E, w ^ e a = h1 a := fun a => IsAlgClosed.exists_pow_nat_eq _ (he a)
  choose w hw using hw
  have hw0 : ∀ a, w a ≠ 0 := fun a h0 => h10 a (by rw [← hw a, h0, zero_pow (he a).ne'])
  have hr := kummerRoots_append G m h1 (fun a => h2 a / h1 a) e e
  apply le_antisymm
  · apply sup_le
    · intro x hx
      exact kummerField_mono K G m h1 e _ _ (by rw [hr]; exact Set.subset_union_left) x hx
    · have hle : KummerCharts.kummerExtension K G m h2 e ≤
          KummerCharts.kummerExtension K G m (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro x (⟨i, hi⟩ | ⟨a, ha⟩)
        · exact kummerRoots_subset_kummerField K G m _ _ (by rw [hr]; exact Or.inl (Or.inl ⟨i, hi⟩))
        · have h1m : x / w a ∈ kummerField K G m (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) :=
            kummerRoots_subset_kummerField K G m _ _ (by
              rw [hr]; refine Or.inr ⟨a, ?_⟩
              rw [div_pow, ha, hw a])
          have h2m : w a ∈ kummerField K G m (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) :=
            kummerRoots_subset_kummerField K G m _ _ (by rw [hr]; exact Or.inl (Or.inr ⟨a, hw a⟩))
          have hx : x = x / w a * w a := by field_simp [hw0 a]
          rw [hx]
          exact mul_mem h1m h2m
      exact fun x hx => hle hx
  · rw [kummerField_eq_sup_adjoin]
    apply sup_le
    · intro x hx
      exact (le_sup_left : kummerField K G m h1 e ≤ _) (mem_kummerField_of_mem K G m h1 e hx)
    · rw [IntermediateField.adjoin_le_iff, hr]
      rintro x ((hG | ⟨a, ha⟩) | ⟨a, ha⟩)
      · exact (le_sup_left : kummerField K G m h1 e ≤ _)
          (kummerRoots_subset_kummerField K G m h1 e (Or.inl hG))
      · exact (le_sup_left : kummerField K G m h1 e ≤ _)
          (kummerRoots_subset_kummerField K G m h1 e (Or.inr ⟨a, ha⟩))
      · have hxw : x * w a ∈ kummerField K G m h2 e :=
          kummerRoots_subset_kummerField K G m h2 e (Or.inr ⟨a, by
            rw [mul_pow, ha, hw a]; field_simp [h10 a]⟩)
        have hwm : w a ∈ kummerField K G m h1 e := kummerRoots_subset_kummerField K G m h1 e (Or.inr ⟨a, hw a⟩)
        have hx : x = x * w a / w a := by field_simp [hw0 a]
        rw [hx]
        exact div_mem ((le_sup_right : kummerField K G m h2 e ≤ _) hxw) ((le_sup_left : kummerField K G m h1 e ≤ _) hwm)

theorem intClosure_sup_etale_of_quotient_isUnit [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (B : Subalgebra k E)
    (hBK : ∀ b ∈ B, b ∈ K) (hfrac : ∀ x ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b)
    (hKE : Algebra.IsAlgebraic K E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h1 h2 : Fin t → E) (e : Fin t → ℕ) (he : ∀ a, 0 < e a) (h10 : ∀ a, h1 a ≠ 0) (h20 : ∀ a, h2 a ≠ 0)
    (hu : ∀ a, h2 a / h1 a ∈ B ∧ h1 a / h2 a ∈ B) :
    ∃ hle : kummerChart K B G m h1 e ≤
        (integralClosure B E).restrictScalars k ⊓ (kummerField K G m h1 e ⊔ kummerField K G m h2 e).toSubalgebra,
      (Subalgebra.inclusion hle).toRingHom.Etale := by
  classical
  set S : Set E := {x | ∃ a, x ^ e a = h2 a / h1 a} with hSdef
  have hS : S.Finite := by
    have : S ⊆ ⋃ a, {x : E | (Polynomial.X ^ e a - Polynomial.C (h2 a / h1 a)).IsRoot x} := by
      rintro x ⟨a, ha⟩
      exact Set.mem_iUnion.2 ⟨a, by simp [ha]⟩
    refine Set.Finite.subset (Set.finite_iUnion fun a => Polynomial.finite_setOfPred_isRoot ?_) this
    exact Polynomial.X_pow_sub_C_ne_zero (he a) _
  have hSu : ∀ x ∈ S, ∃ n, 0 < n ∧ ∃ v ∈ B, v⁻¹ ∈ B ∧ v ≠ 0 ∧ x ^ n = v := by
    rintro x ⟨a, ha⟩
    refine ⟨e a, he a, h2 a / h1 a, (hu a).1, ?_, div_ne_zero (h20 a) (h10 a), ha⟩
    rw [inv_div]; exact (hu a).2
  obtain ⟨hle, hfe⟩ := kummerChart_ext_finEtale_of_isAlgebraic K B hBK hfrac hKE G m h1 e
    (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) S hS
    (kummerRoots_append G m h1 (fun a => h2 a / h1 a) e e) hSu
  have hM := kummerField_sup_eq_quotient K G m h1 h2 e he h10 h20
  have key : ∀ N : IntermediateField k E,
      kummerField K G m (Fin.append h1 (fun a => h2 a / h1 a)) (Fin.append e e) = N →
      ∃ hle : kummerChart K B G m h1 e ≤ (integralClosure B E).restrictScalars k ⊓ N.toSubalgebra,
        (Subalgebra.inclusion hle).toRingHom.Etale := by
    rintro N rfl
    exact ⟨hle, hfe.2⟩
  exact key _ hM.symm

theorem le_localizationAt_of_prime (A : Subalgebra k E) (p : Ideal A) : ∀ a ∈ A, a ∈ Desingularization.LogRegularModels.localizationAt A p :=
  fun a ha => Algebra.subset_adjoin (Or.inl ha)

end Z1

section Holds

theorem trivAffine_kummerChart_compatible : KummerChartsCompatibleOnList.{u} := by
  intro k E _ _ _ K F X π hS ff V La hLa A h A' h' hA hA'
  obtain ⟨hk, hch, hE, hKE, -⟩ := hS
  haveI := hch
  haveI := hE
  intro R hR hR'
  obtain ⟨p, hp, rfl⟩ := hR
  set R0 := Desingularization.LogRegularModels.localizationAt A p with hR0
  have he : ∀ a, 0 < La.order a := fun a => (hLa.2 a).2.2

  have hBK : ∀ b ∈ Statement.mapToExtension K R0, b ∈ K := by
    intro b hb
    obtain ⟨x, -, rfl⟩ := Subalgebra.mem_map.1 hb
    exact x.2
  have hfrac : ∀ x ∈ K, ∃ a ∈ Statement.mapToExtension K R0, ∃ b ∈ Statement.mapToExtension K R0, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hA.1.2.1 ⟨x, hx⟩
    refine ⟨(a : E), Subalgebra.mem_map.2 ⟨a, le_localizationAt_of_prime A p a ha, rfl⟩, (b : E),
      Subalgebra.mem_map.2 ⟨b, le_localizationAt_of_prime A p b hb, rfl⟩, ?_, ?_⟩
    · intro h0; exact hb0 (Subtype.ext h0)
    · have := congrArg (fun z : K => (z : E)) hab
      simpa using this

  have hdiv : ∀ (g1 g2 : Fin La.length → K), (∀ a, g1 a ≠ 0) → (∀ a, g2 a ≠ 0) →
      (∀ a, spanIn R0 {g1 a} = spanIn R0 {g2 a}) → ∀ a, LocalGoodness.toEFamily g2 a / LocalGoodness.toEFamily g1 a ∈ Statement.mapToExtension K R0 := by
    intro g1 g2 h10 h20 hsp a
    have hm : g2 a ∈ spanIn R0 {g1 a} := by
      rw [hsp a]; exact Submodule.subset_span rfl
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
    have hr' : g2 a = (r : K) * g1 a := by rw [← hr]; rfl
    refine Subalgebra.mem_map.2 ⟨r, r.2, ?_⟩
    show ((r : K) : E) = ((g2 a : K) : E) / ((g1 a : K) : E)
    have h1E : ((g1 a : K) : E) ≠ 0 := fun h0 => h10 a (Subtype.ext h0)
    rw [hr']
    push_cast
    field_simp [h1E]
  have hRA : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hsp : ∀ a, spanIn R0 {h a} = spanIn R0 {h' a} := by
    intro a
    rw [← (hA.2.2 a).2 R0 hRA, ← (hA'.2.2 a).2 R0 hR']
  have h0 : ∀ a, h a ≠ 0 := fun a => (hA.2.2 a).1
  have h0' : ∀ a, h' a ≠ 0 := fun a => (hA'.2.2 a).1
  have hE0 : ∀ a, LocalGoodness.toEFamily h a ≠ 0 := fun a h1 => h0 a (Subtype.ext h1)
  have hE0' : ∀ a, LocalGoodness.toEFamily h' a ≠ 0 := fun a h1 => h0' a (Subtype.ext h1)
  have hu : ∀ a, LocalGoodness.toEFamily h' a / LocalGoodness.toEFamily h a ∈ Statement.mapToExtension K R0 ∧ LocalGoodness.toEFamily h a / LocalGoodness.toEFamily h' a ∈ Statement.mapToExtension K R0 := fun a =>
    ⟨hdiv h h' h0 h0' hsp a, hdiv h' h h0' h0 (fun b => (hsp b).symm) a⟩
  have hu' : ∀ a, LocalGoodness.toEFamily h a / LocalGoodness.toEFamily h' a ∈ Statement.mapToExtension K R0 ∧ LocalGoodness.toEFamily h' a / LocalGoodness.toEFamily h a ∈ Statement.mapToExtension K R0 := fun a =>
    ⟨(hu a).2, (hu a).1⟩
  obtain ⟨hle1, het1⟩ := intClosure_sup_etale_of_quotient_isUnit K (Statement.mapToExtension K R0) hBK hfrac hKE (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) (LocalGoodness.toEFamily h') La.order
    he hE0 hE0' hu
  have H2 := intClosure_sup_etale_of_quotient_isUnit K (Statement.mapToExtension K R0) hBK hfrac hKE (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h') (LocalGoodness.toEFamily h) La.order
    he hE0' hE0 hu'
  rw [sup_comm] at H2
  obtain ⟨hle2, het2⟩ := H2
  exact ⟨hle1, hle2, het1, het2⟩

end Holds

end Foliation.AllRanks.Global.Assembly
