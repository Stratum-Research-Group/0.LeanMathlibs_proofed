import Foliation.Curves.LocalToGlobal.KummerNormalizationNoetherian
import Foliation.Compat.Families.IntegralElementsEtale

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal Polynomial

section State

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem mem_Ot_of_isIntegral_over_base {x : L} (hx : IsIntegral (O.map (IsScalarTower.toAlgHom k K L)) x) : x ∈ P.normalization :=
  mem_overring_of_isIntegral O P.normalization P.normalization_spec hx

theorem isLocalRing_kummerIntegralClosure_and_le_Ot [IsLocalRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    IsLocalRing (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∧
      kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots ≤ P.normalization := by
  classical
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  have hle : kummerIntegralClosure K OL P.roots ≤ P.normalization := fun x hx => mem_Ot_of_isIntegral_over_base O P (mem_kummerIntegralClosure.mp hx).2
  have hm0 : (P.exponent : L) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.one_le_exponent; omega)
  have hμ : ∀ z : L, z ^ P.exponent = 1 → z ∈ P.normalization := by
    intro z hz
    refine mem_Ot_of_isIntegral_over_base O P (IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_)
    rw [hz]; exact isIntegral_one
  have hminv : (P.exponent : L)⁻¹ ∈ P.normalization := by
    have e1 : (P.exponent : L)⁻¹ = algebraMap k L (P.exponent : k)⁻¹ := by rw [map_inv₀, _root_.map_natCast]
    rw [e1]; exact P.normalization.algebraMap_mem _
  have hnm' : ∀ i, ∃ g : K, P.roots i ^ P.exponent = algebraMap K L g := fun i => by
    obtain ⟨g, -, hg⟩ := P.roots_pow_mem i; exact ⟨g, hg⟩
  let H : IsKummerGradingDatum P.exponent P.roots P.inertia OL :=
    { one_le := P.one_le_exponent
      ne_zero := P.roots_ne_zero
      pow_mem_range := hnm'
      fixesRootsOfUnity := fun σ hσ => fixesRootsOfUnity_of_inertia P.exponent P.one_le_exponent P.normalization.toSubring hminv hm0 hμ σ (P.inertia_sub_nonunit σ hσ)
      kummerMonomial_mem_range := fun a ha => (P.monomial_mem_range_iff a).mpr ha
      subset_range_algebraMap := fun x hx => by
        obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
        exact ⟨c, rfl⟩ }
  have HT : IsInertiaOverring P.exponent P.inertia OL P.roots P.normalization := ⟨hle, hμ, P.inertia_sub_nonunit⟩
  haveI : Finite P.inertia := P.inertia_finite
  haveI : Fintype P.inertia := Fintype.ofFinite _
  let rep : KummerGradingGroup H.ne_zero P.inertia → (Fin P.numRoots → ℤ) := fun χ => Quotient.out χ.down
  have hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero P.inertia) = χ.down := fun χ => Quotient.out_eq _
  haveI hfr : IsFractionRing O K := IsFractionRing.of_field (R := O) (K := K) (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have hmapK : O.map (IsScalarTower.toAlgHom k K K) = O := by
    ext x; simp [Subalgebra.mem_map]
  have hOnorm : ∀ c : K, IsIntegral OL (algebraMap K L c) → algebraMap K L c ∈ OL := by
    intro c hc
    have h1 : IsIntegral (O.map (IsScalarTower.toAlgHom k K K)) c :=
      (isIntegral_map_iff_of_algHom O (Algebra.ofId K L) c).mpr hc
    rw [hmapK] at h1
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    exact Subalgebra.mem_map.mpr ⟨y, y.2, by rw [← hy]; rfl⟩
  haveI : IsLocalRing OL :=
    (Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K L)
      (algebraMap K L).injective).toRingEquiv.isLocalRing
  exact ⟨isLocalRing_kummerIntegralClosure H hrep hOnorm HT, hle⟩

end State

theorem isIntegral_and_minpoly_monic_of_pow_eq_one {R L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L]
    [Module.IsTorsionFree R L] {m : ℕ} (hm : 1 ≤ m) (c : R) (hc : c * (m : R) = 1) (ζ : L) (hζ : ζ ^ m = 1) :
    IsIntegral R ζ ∧ (minpoly R ζ).Monic ∧
      ∃ p₁ p₂ : R[X], derivative (minpoly R ζ) * p₁ + minpoly R ζ * p₂ = 1 := by
  have hint : IsIntegral R ζ := by
    refine ⟨X ^ m - 1, monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hζ]
  refine ⟨hint, minpoly.monic hint, ?_⟩
  obtain ⟨Ψ, hΨ⟩ := minpoly.isIntegrallyClosed_dvd hint (p := X ^ m - 1) (by simp [hζ])
  have h2 := congrArg derivative hΨ
  rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul] at h2
  have h3 : C c * C (m : R) = 1 := by rw [← C_mul, hc, C_1]
  have hX : X * X ^ (m - 1) = (X : R[X]) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  refine ⟨C c * X * Ψ, C c * X * derivative Ψ - Ψ, ?_⟩
  linear_combination (-(C c * X)) * h2 + hΨ + (X * X ^ (m - 1)) * h3 + hX

theorem etale_adjoin_root_of_unity {R L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L]
    [Module.IsTorsionFree R L] {m : ℕ} (hm : 1 ≤ m) (c : R) (hc : c * (m : R) = 1) (ζ : L) (hζ : ζ ^ m = 1) :
    Algebra.Etale R (Algebra.adjoin R ({ζ} : Set L)) := by
  obtain ⟨hint, hmon, p₁, p₂, hp⟩ := isIntegral_and_minpoly_monic_of_pow_eq_one hm c hc ζ hζ
  let P0 : StandardEtalePair R :=
    { f := minpoly R ζ
      monic_f := hmon
      g := 1
      cond := ⟨p₁, p₂, 0, by rw [pow_zero]; exact hp⟩ }
  haveI : IsLocalization.Away (1 : AdjoinRoot P0.f) (Localization.Away (AdjoinRoot.mk P0.f P0.g)) := by
    have : AdjoinRoot.mk P0.f P0.g = 1 := _root_.map_one _
    rw [← this]; infer_instance
  let e1 : Localization.Away (AdjoinRoot.mk P0.f P0.g) ≃ₐ[R] AdjoinRoot P0.f :=
    ((IsLocalization.atOne (AdjoinRoot P0.f) (Localization.Away (AdjoinRoot.mk P0.f P0.g))).symm).restrictScalars R
  exact Algebra.Etale.of_equiv ((P0.equivAwayAdjoinRoot.trans e1).trans (minpoly.equivAdjoin hint))

section State2

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem exists_div_eq_of_adjoin_root_of_unity (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) (B : Subring L)
    (hO : ∀ a ∈ O, algebraMap K L a ∈ B) (hn : ∀ i, P.roots i ∈ B) (hζ : P.ζ ∈ B) (x : L) :
    ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := by
  let T : IntermediateField K L :=
    { carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by
          rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => by
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac c
        exact ⟨algebraMap K L a, hO a ha, algebraMap K L b, hO b hb, (_root_.map_ne_zero _).mpr hb0, by
          rw [map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin K (insert P.ζ (Set.range P.roots)) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨P.ζ, hζ, 1, B.one_mem, one_ne_zero, by simp⟩
    · exact ⟨P.roots i, hn i, 1, B.one_mem, one_ne_zero, by simp⟩
  rw [P.adjoin_roots_eq_top] at hle
  exact hle (IntermediateField.mem_top (x := x))

end State2

section State3

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem essentiallyEtale_Ot_over_kummerIntegralClosure [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    ∃ hle : kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots ≤ P.normalization,
      IsLocalHom (Subalgebra.inclusion hle).toRingHom ∧
      @Algebra.EssentiallyEtale (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) P.normalization _ _
        (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  classical
  obtain ⟨hloc, hle⟩ := isLocalRing_kummerIntegralClosure_and_le_Ot O P hfrac
  obtain ⟨hnoeth, hic, -⟩ := kummerIntegralClosure_noetherian_normal_dim O P hfrac
  haveI := hloc
  haveI := hic
  let OL := O.map (IsScalarTower.toAlgHom k K L)
  let Os := kummerIntegralClosure K OL P.roots
  have hOLOs : ∀ x ∈ OL, x ∈ Os := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.mp hx
    exact mem_kummerIntegralClosure.mpr ⟨IntermediateField.algebraMap_mem _ _, isIntegral_algebraMap (x := (⟨_, hx⟩ : OL))⟩
  let c : Os := algebraMap k Os (P.exponent : k)⁻¹
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hc : c * (P.exponent : Os) = 1 := by
    apply Subtype.ext
    have hm0 : (P.exponent : L) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.one_le_exponent; omega)
    simp only [c]
    simp
    exact inv_mul_cancel₀ hm0
  haveI hEt : Algebra.Etale Os (Algebra.adjoin Os ({P.ζ} : Set L)) :=
    etale_adjoin_root_of_unity P.one_le_exponent c hc P.ζ P.hζ.pow_eq_one
  let Bz := Algebra.adjoin Os ({P.ζ} : Set L)
  letI : CommRing Os := Os.toCommRing
  letI : CommRing Bz := Bz.toCommRing
  letI aOB : Algebra Os Bz := Bz.algebra
  letI aBL : Algebra Bz L := Bz.toAlgebra
  letI aOL : Algebra Os L := Os.toAlgebra
  letI : @IsScalarTower Os Bz L aOB.toSMul aBL.toSMul aOL.toSMul :=
    @IsScalarTower.of_algebraMap_eq Os Bz L Os.toCommSemiring Bz.toCommSemiring inferInstance
      aOB aBL aOL (fun _ => rfl)

  have hOsBz : ∀ x ∈ Os, x ∈ Bz := fun x hx => Bz.algebraMap_mem (⟨x, hx⟩ : Os)
  have hgenB : ∀ x : L, ∃ a b : Bz, algebraMap Bz L b ≠ 0 ∧ x = algebraMap Bz L a / algebraMap Bz L b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_div_eq_of_adjoin_root_of_unity O P hfrac Bz.toSubring
      (fun a ha => hOsBz _ (hOLOs _ (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)))
      (fun i => hOsBz _ (mem_kummerIntegralClosure.mpr ⟨IntermediateField.subset_adjoin K _ (Set.mem_range_self i),
        by obtain ⟨g, hg, hgn⟩ := P.roots_pow_mem i
           refine IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_
           rw [hgn]; exact isIntegral_algebraMap (x := (⟨_, Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩⟩ : OL))⟩))
      (Algebra.subset_adjoin (Set.mem_singleton _)) x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩
  have hinj : Function.Injective (algebraMap Os L) := Subtype.val_injective
  have hBint : ∀ x : L, IsIntegral OL x → x ∈ Bz := by
    intro x hx
    have h1 : IsIntegral Bz x := IsIntegral.map_of_comp_eq
      ({ toFun := fun z => ⟨z, hOsBz _ (hOLOs _ z.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } : OL →+* Bz) (RingHom.id L) (by ext z; rfl) hx
    obtain ⟨b, hb⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_algebraMap_of_isIntegral_of_etale (P := Os) (B := Bz) (K := L) hinj hgenB x h1
    rw [hb]; exact b.2
  have hζint : IsIntegral OL P.ζ := by
    refine IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_
    rw [P.hζ.pow_eq_one]; exact isIntegral_one
  have hBzInt : ∀ b ∈ Bz, IsIntegral OL b := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hζint
    | algebraMap z => exact (mem_kummerIntegralClosure.mp z.2).2
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hBzOt : ∀ b ∈ Bz, b ∈ P.normalization := fun b hb => mem_Ot_of_isIntegral_over_base O P (hBzInt b hb)

  obtain ⟨M, hMmax, hOtM⟩ := P.normalization_spec
  let IC := integralClosure OL L
  let toIC : Bz →+* IC :=
    { toFun := fun b => ⟨b, hBzInt b b.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let q : Ideal Bz := M.comap toIC
  haveI : q.IsPrime := Ideal.comap_isPrime toIC M
  let jBO : Bz →+* P.normalization :=
    { toFun := fun b => ⟨b, hBzOt b b.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI aBN : Algebra Bz P.normalization := jBO.toAlgebra
  have hMne : ∀ b : IC, b ∉ M → (b : L) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this]; exact M.zero_mem)
  have hlocz : IsLocalization q.primeCompl P.normalization := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · have hy : toIC y ∉ M := y.2
      have hinvOt : ((y : Bz) : L)⁻¹ ∈ P.normalization := by
        have : ((y : Bz) : L)⁻¹ ∈ (P.normalization : Set L) := by
          rw [hOtM]; exact ⟨1, toIC y, hy, by simp; rfl⟩
        exact this
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinvOt⟩, Subtype.ext ?_⟩
      show ((y : Bz) : L) * ((y : Bz) : L)⁻¹ = 1
      exact mul_inv_cancel₀ (hMne (toIC y) hy)
    · have hz : (z : L) ∈ (P.normalization : Set L) := z.2
      rw [hOtM] at hz
      obtain ⟨a, b, hb, hzab⟩ := hz
      have ha' : (a : L) ∈ Bz := hBint _ a.2
      have hb' : (b : L) ∈ Bz := hBint _ b.2
      have hbq : (⟨b, hb'⟩ : Bz) ∈ q.primeCompl := fun h => hb (by
        have : toIC ⟨b, hb'⟩ = b := Subtype.ext rfl
        rw [← this]; exact h)
      refine ⟨(⟨a, ha'⟩, ⟨⟨b, hb'⟩, hbq⟩), Subtype.ext ?_⟩
      show (z : L) * (b : L) = (a : L)
      rw [hzab, div_mul_cancel₀ _ (hMne b hb)]
    · refine ⟨1, ?_⟩
      have : x = y := Subtype.ext (congrArg (fun w : P.normalization => (w : L)) hxy)
      rw [this]
  let e : Localization.AtPrime q ≃ₐ[Bz] P.normalization := IsLocalization.algEquiv q.primeCompl _ _
  letI aON : Algebra Os P.normalization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI : @IsScalarTower Os Bz P.normalization aOB.toSMul aBN.toSMul aON.toSMul :=
    @IsScalarTower.of_algebraMap_eq Os Bz P.normalization Os.toCommSemiring Bz.toCommSemiring
      P.normalization.toSemiring aOB aBN aON (fun _ => rfl)
  let e' : Localization.AtPrime q ≃ₐ[Os] P.normalization := e.restrictScalars Os
  refine ⟨hle, ?_, ⟨Bz, inferInstance, inferInstance, hEt, q, inferInstance, ⟨e'⟩⟩⟩

  let toICs : Os →+* IC :=
    { toFun := fun z => ⟨z, (mem_kummerIntegralClosure.mp z.2).2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra Os IC := toICs.toAlgebra
  haveI : Algebra.IsIntegral Os IC := by
    constructor
    intro w
    have h1 : IsIntegral Os (w : L) := IsIntegral.map_of_comp_eq
      ({ toFun := fun z => ⟨z, hOLOs _ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl } : OL →+* Os) (RingHom.id L) (by ext z; rfl) w.2
    let v : IC →ₐ[Os] L := { IC.val.toRingHom with commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff v Subtype.val_injective).mp h1
  have hJ : (M.comap (algebraMap Os IC)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
  have hJeq : M.comap (algebraMap Os IC) = maximalIdeal Os := IsLocalRing.eq_maximalIdeal hJ
  constructor
  intro x hx
  by_contra hnu
  have hxm : x ∈ maximalIdeal Os := hnu
  rw [← hJeq] at hxm
  obtain ⟨⟨w, hw⟩, hxw⟩ := hx.exists_right_inv
  have hw' : w ∈ (P.normalization : Set L) := hw
  rw [hOtM] at hw'
  obtain ⟨a, b, hb, hwab⟩ := hw'
  have h1 : (x : L) * w = 1 := congrArg (fun z : P.normalization => (z : L)) hxw
  rw [hwab] at h1
  have h2 : (x : L) * (a : L) = (b : L) := by
    rw [mul_div_assoc', div_eq_one_iff_eq (hMne b hb)] at h1; exact h1
  apply hb
  have h3 : b = algebraMap Os IC x * a := Subtype.ext h2.symm
  rw [h3]
  exact M.mul_mem_right _ hxm

end State3

end Foliation.Curves.LocalToGlobal
