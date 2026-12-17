import Foliation.AllRanks.Local.GoodLocus.IzumiLinearBound
import Foliation.Curves.GlobalStep.PhiNonposAtGoodPoint
import Foliation.AllRanks.Local.GoodLocus.IzumiExtension

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.CompleteModels Curves.GlobalStep WithZero

universe u

section Loc

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
  {L : Type u} [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]

noncomputable def atPrimeToFractionField (p : Ideal B) [p.IsPrime] : Localization.AtPrime p →+* L :=
  IsLocalization.lift (M := p.primeCompl) (g := algebraMap B L) (fun y => isUnit_iff_ne_zero.2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      (fun h0 => y.2 (by rw [h0]; exact p.zero_mem)))))

theorem atPrimeToFractionField_algebraMap (p : Ideal B) [p.IsPrime] (b : B) :
    atPrimeToFractionField (L := L) p (algebraMap B (Localization.AtPrime p) b) = algebraMap B L b :=
  IsLocalization.lift_eq _ _

theorem atPrimeToFractionField_mk'_mul (p : Ideal B) [p.IsPrime] (a : B) (s : p.primeCompl) :
    atPrimeToFractionField (L := L) p (IsLocalization.mk' (Localization.AtPrime p) a s) * algebraMap B L s =
      algebraMap B L a := by
  rw [← atPrimeToFractionField_algebraMap p (s : B), ← map_mul, IsLocalization.mk'_spec, atPrimeToFractionField_algebraMap]

theorem algebraMap_primeCompl_ne_zero (p : Ideal B) [p.IsPrime] (s : p.primeCompl) :
    algebraMap B L s ≠ 0 :=
  IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
    (fun h0 => s.2 (by rw [h0]; exact p.zero_mem)))

theorem atPrimeToFractionField_mk' (p : Ideal B) [p.IsPrime] (a : B) (s : p.primeCompl) :
    atPrimeToFractionField (L := L) p (IsLocalization.mk' (Localization.AtPrime p) a s) =
      algebraMap B L a / algebraMap B L s := by
  rw [eq_div_iff (algebraMap_primeCompl_ne_zero p s), atPrimeToFractionField_mk'_mul]

theorem atPrimeToFractionField_injective (p : Ideal B) [p.IsPrime] : Function.Injective (atPrimeToFractionField (L := L) p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  have h := atPrimeToFractionField_mk'_mul (L := L) p a s
  rw [hx, zero_mul] at h
  have ha : a = 0 := IsFractionRing.injective B L (by rw [← h, map_zero])
  show IsLocalization.mk' (Localization.AtPrime p) a s = 0
  rw [ha, IsLocalization.mk'_zero]

noncomputable def atPrimeToFractionFieldAlgHom (p : Ideal B) [p.IsPrime] : Localization.AtPrime p →ₐ[k] L :=
  { atPrimeToFractionField (L := L) p with
    commutes' := fun c => by
      show atPrimeToFractionField p (algebraMap k (Localization.AtPrime p) c) = algebraMap k L c
      rw [IsScalarTower.algebraMap_apply k B (Localization.AtPrime p),
        IsScalarTower.algebraMap_apply k B L]
      exact atPrimeToFractionField_algebraMap p _ }

theorem atPrimeToFractionFieldAlgHom_apply (p : Ideal B) [p.IsPrime] (x : Localization.AtPrime p) :
    atPrimeToFractionFieldAlgHom (k := k) (L := L) p x = atPrimeToFractionField p x := rfl

theorem algebraMap_mem_range_atPrimeToFractionFieldAlgHom (p : Ideal B) [p.IsPrime] (b : B) :
    algebraMap B L b ∈ (atPrimeToFractionFieldAlgHom (k := k) (L := L) p).range :=
  ⟨algebraMap B _ b, atPrimeToFractionField_algebraMap p b⟩

theorem isFractionRing_range_atPrimeToFractionFieldAlgHom (p : Ideal B) [p.IsPrime] :
    IsFractionRing (atPrimeToFractionFieldAlgHom (k := k) (L := L) p).range L := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y (Subtype.ext ?_)
    exact h
  · obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hs0 : algebraMap B L s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    refine ⟨(⟨algebraMap B L a, algebraMap_mem_range_atPrimeToFractionFieldAlgHom p a⟩, ⟨⟨algebraMap B L s, algebraMap_mem_range_atPrimeToFractionFieldAlgHom p s⟩,
      mem_nonZeroDivisors_of_ne_zero fun h => hs0 (congrArg Subtype.val h)⟩), ?_⟩
    show algebraMap B L a / algebraMap B L s * algebraMap B L s = algebraMap B L a
    exact div_mul_cancel₀ _ hs0
  · rw [Subtype.ext hxy]

theorem valuationDominates_range_of_isCentredAt (p : Ideal B) [p.IsPrime] (μ : AddValuation L (WithTop ℤ))
    (hcen : IsCentredAt μ p) :
    ValuationDominates μ (((atPrimeToFractionFieldAlgHom (k := k) (L := L) p).range : Subalgebra k L) : Set L) := by
  have hs0 : ∀ s : p.primeCompl, μ (algebraMap B L s) = 0 := fun s => by
    obtain ⟨h0, h1⟩ := hcen s
    refine le_antisymm ?_ h0
    by_contra h
    exact s.2 (h1.1 (lt_of_not_ge h))
  have hval : ∀ (a : B) (s : p.primeCompl), μ (algebraMap B L a / algebraMap B L s) = μ (algebraMap B L a) := by
    intro a s
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, hs0, neg_zero, add_zero]
  have hform : ∀ x ∈ (((atPrimeToFractionFieldAlgHom (k := k) (L := L) p).range : Subalgebra k L) : Set L),
      ∃ (a : B) (s : p.primeCompl), x = algebraMap B L a / algebraMap B L s := by
    rintro x ⟨y, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    exact ⟨a, s, (atPrimeToFractionField_mk' p a s)⟩
  have hnn : ∀ x ∈ (((atPrimeToFractionFieldAlgHom (k := k) (L := L) p).range : Subalgebra k L) : Set L), 0 ≤ μ x := by
    intro x hx
    obtain ⟨a, s, rfl⟩ := hform x hx
    rw [hval]; exact (hcen a).1
  intro x hx
  refine ⟨hnn x hx, ?_⟩
  obtain ⟨a, s, rfl⟩ := hform x hx
  rw [hval]
  constructor
  · intro hpos
    by_cases hx0 : algebraMap B L a / algebraMap B L s = 0
    · exact Or.inl hx0
    · refine Or.inr fun hinv => ?_
      have h2 := hnn _ hinv
      have h3 : μ (algebraMap B L a / algebraMap B L s) + μ (algebraMap B L a / algebraMap B L s)⁻¹ = 0 := by
        rw [← AddValuation.map_mul, mul_inv_cancel₀ hx0, AddValuation.map_one]
      rw [hval] at h3
      have h4 : 0 < μ (algebraMap B L a) + μ (algebraMap B L a / algebraMap B L s)⁻¹ :=
        lt_of_lt_of_le hpos (le_add_of_nonneg_right h2)
      rw [h3] at h4
      exact lt_irrefl _ h4
  · intro hnu
    by_contra hnp
    have hap : a ∉ p := fun h => hnp ((hcen a).2.2 h)
    have ha0 : algebraMap B L a ≠ 0 := algebraMap_primeCompl_ne_zero p ⟨a, Ideal.mem_primeCompl_iff.2 hap⟩
    rcases hnu with h | h
    · exact (div_ne_zero ha0 (algebraMap_primeCompl_ne_zero p s)) h
    · apply h
      rw [inv_div]
      exact ⟨IsLocalization.mk' (Localization.AtPrime p) (s : B) (⟨a, Ideal.mem_primeCompl_iff.2 hap⟩ : p.primeCompl),
        atPrimeToFractionField_mk' p _ _⟩

end Loc

theorem izumi_linear_bound_divisorial : IzumiLinearBound.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ p _ hreg μ hdiv hcen
  classical
  haveI := hreg
  let φ := atPrimeToFractionFieldAlgHom (k := k) (L := L) p
  have hinj : Function.Injective φ := atPrimeToFractionField_injective (L := L) p
  let S : Subalgebra k L := φ.range
  let e : Localization.AtPrime p ≃ₐ[k] S := AlgEquiv.ofInjective φ hinj
  haveI : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  haveI : Algebra.EssFiniteType k S := Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  haveI : IsFractionRing S L := isFractionRing_range_atPrimeToFractionFieldAlgHom p
  haveI : Infinite (ResidueField S) :=
    Infinite.of_injective (algebraMap k (ResidueField S)) (algebraMap k (ResidueField S)).injective
  have hdom : ValuationDominates μ (S : Set L) := valuationDominates_range_of_isCentredAt p μ hcen
  obtain ⟨h1, hm, -, n, hdim, htr⟩ := izumiDivisorial_fractionRingValuation S μ hdiv hdom
  obtain ⟨C, hC⟩ := izumiLinear_of_trdeg (fractionRingValuation S μ) h1 hm n hdim htr
  refine ⟨C, fun b d hb => ?_⟩
  let f : S := e (algebraMap B (Localization.AtPrime p) b)
  have hfL : (f : L) = algebraMap B L b := by
    exact atPrimeToFractionField_algebraMap p b
  have hfm : f ∉ maximalIdeal S ^ (d + 1) := by
    intro hmem
    apply hb
    have hmax : Ideal.map e.symm.toRingEquiv (maximalIdeal S) = maximalIdeal (Localization.AtPrime p) :=
      IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv _)
    have h2 := Ideal.mem_map_of_mem e.symm.toRingEquiv hmem
    rw [Ideal.map_pow, hmax] at h2
    have h3 : e.symm.toRingEquiv f = algebraMap B (Localization.AtPrime p) b := e.symm_apply_apply _
    rw [h3] at h2
    exact h2
  have hb0 : algebraMap B L b ≠ 0 := by
    intro h0
    apply hb
    have : b = 0 := IsFractionRing.injective B L (by rw [h0, map_zero])
    rw [this, map_zero]
    exact Submodule.zero_mem _
  have hμnn := (hcen b).1
  have hne : μ (algebraMap B L b) ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
  have hz0 : 0 ≤ z := by rw [← hz] at hμnn; exact_mod_cast hμnn
  have hv : fractionRingValuation S μ (algebraMap S (FractionRing S) f) ≤ exp (-((z.toNat : ℕ) : ℤ)) := by
    rw [fractionRingValuation_algebraMap, hfL, ← hz, withTopToMultiplicative_coe, Int.toNat_of_nonneg hz0]
  have hq := hC f d hfm z.toNat hv
  rw [← hz]
  exact WithTop.coe_le_coe.2 (by omega)

end Foliation.AllRanks.Local.GoodLocus
