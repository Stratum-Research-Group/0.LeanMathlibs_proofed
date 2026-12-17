import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section Unit

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_logDerivations_units_mul_iff (O : Subalgebra k E) {ι : Type*} (x u : ι → O) (hu : ∀ i, IsUnit (u i))
    (D : Derivation k O O) : D ∈ CodimOne.PowerSeries.logDerivations k O (fun i => u i * x i) ↔ D ∈ CodimOne.PowerSeries.logDerivations k O x := by
  show (∀ i, D (u i * x i) ∈ Ideal.span {u i * x i}) ↔ ∀ i, D (x i) ∈ Ideal.span {x i}
  refine forall_congr' fun i => ?_
  rw [Ideal.span_singleton_mul_left_unit (hu i), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hx : x i * D (u i) ∈ Ideal.span {x i} := Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  constructor
  · intro h
    have h2 : u i * D (x i) ∈ Ideal.span {x i} := by
      have := Ideal.sub_mem _ h hx; rwa [add_sub_cancel_right] at this
    exact (Ideal.unit_mul_mem_iff_mem _ (hu i)).mp h2
  · intro h
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) hx

theorem logFoliationOn_units_mul (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {ι : Type*}
    (x u : ι → O) (hu : ∀ i, IsUnit (u i)) : logFoliationOn K F O (fun i => u i * x i) = logFoliationOn K F O x := by
  ext D
  show D ∈ CodimOne.PowerSeries.logDerivations k O _ ∧ D ∈ foliationOn K F O ↔ D ∈ CodimOne.PowerSeries.logDerivations k O x ∧ D ∈ foliationOn K F O
  rw [mem_logDerivations_units_mul_iff O x u hu D]

theorem isFreeStronglyGoodAt_units_mul_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι : Type*} (x u : ι → O) (hu : ∀ i, IsUnit (u i)) : IsFreeStronglyGoodAt K F O (fun i => u i * x i) ↔ IsFreeStronglyGoodAt K F O x := by
  unfold IsFreeStronglyGoodAt
  rw [logFoliationOn_units_mul K F O x u hu]

end Unit

section Open

variable (k : Type u) [Field k] [CharZero k]

def IsFreeStronglyGoodEssEtaleInvariant : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (S S' : Subalgebra k E) (hle : S ≤ S'), Algebra.IsAlgebraic K E →
    (∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) → Algebra.EssFiniteType k S →
    IsRegularLocalRing S → IsRegularLocalRing S' →
    IsLocalHom (Subalgebra.inclusion hle) →
    @Algebra.EssentiallyEtale S S' _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra →
    ∀ (r : ℕ) (x : Fin r → S), IsFreeStronglyGoodAt K F S x ↔ IsFreeStronglyGoodAt K F S' (fun i => Subalgebra.inclusion hle (x i))

def KummerRootChangeHasEssEtaleCover : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (K : IntermediateField k E) (A : Subalgebra k E) (q : Ideal A),
    IsAlgClosed E → Algebra.IsAlgebraic K E → (A : Set E) ⊆ K → A.FG → IsIntegrallyClosed A →
    (∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) → q.IsPrime →
    ∀ (r m : ℕ) (G n ups n' : Fin r → E), IsWeakKummerData K (localizationAt A q) G n m → (∀ i, n' i = ups i * n i) →
      (∀ i, IsUnitIn (localizationAt A q) (ups i ^ m)) → IsWeakKummerData K (localizationAt A q) (fun i => n' i ^ m) n' m →
      ∀ M' : Ideal (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m), M'.IsMaximal →
      ∃ (M : Ideal (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m)) (S'' : Subalgebra k E)
        (h1 : localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) M ≤ S'') (h2 : localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m) M' ≤ S''),
        M.IsMaximal ∧ IsRegularLocalRing S'' ∧
        Algebra.EssFiniteType k (localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) M) ∧
        Algebra.EssFiniteType k (localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m) M') ∧
        IsLocalHom (Subalgebra.inclusion h1) ∧
        @Algebra.EssentiallyEtale (localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) M) S'' _ _ (Subalgebra.inclusion h1).toRingHom.toAlgebra ∧
        IsLocalHom (Subalgebra.inclusion h2) ∧
        @Algebra.EssentiallyEtale (localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m) M') S'' _ _ (Subalgebra.inclusion h2).toRingHom.toAlgebra ∧
        ∀ i, IsUnitIn S'' (ups i)

end Open

section Red

variable {k : Type u} [Field k] [CharZero k]

theorem mem_localizationAt_kummerNormalization {E : Type u} [Field E] [Algebra k E] (K : IntermediateField k E) (A : Subalgebra k E)
    (q : Ideal A) (hq : q.IsPrime) (hAK : (A : Set E) ⊆ K) {r : ℕ} (n : Fin r → E) (m : ℕ)
    (M : Ideal (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m)) (hM : M.IsPrime) (a : E) (ha : a ∈ A) :
    a ∈ localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) M := by
  have h1 : a ∈ localizationAt A q := mem_localizationAt_of_mem A hq ⟨a, ha⟩
  have h2 : a ∈ Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m := by
    refine ⟨?_, ?_⟩
    · show IsIntegral (localizationAt A q) a
      have : IsIntegral (localizationAt A q) (algebraMap (localizationAt A q) E ⟨a, h1⟩) := isIntegral_algebraMap
      exact this
    · exact (IntermediateField.adjoin K _).algebraMap_mem (⟨a, hAK ha⟩ : K)
  exact mem_localizationAt_of_mem _ hM ⟨a, h2⟩

theorem stronglyGoodRenaming_of_iffEssEtale_of_kummerCover (hT : IsFreeStronglyGoodEssEtaleInvariant.{u} k) (hK : KummerRootChangeHasEssEtaleCover.{u} k) : FreeStronglyGoodOfUnitRescaling.{u} k := by
  intro E _ _ K F A q hE hAlg hAK hfg hic hfrac hq r m G n ups n' hVG hn' hups hW' M' hM'
  obtain ⟨M, S'', h1, h2, hMmax, hreg'', hft, hft', hl1, he1, hl2, he2, hupsU⟩ :=
    hK E K A q hE hAlg hAK hfg hic hfrac hq r m G n ups n' hVG.1 hn' hups hW' M' hM'
  obtain ⟨nb, hnb, hgg⟩ := hVG.2 M hMmax
  obtain ⟨hreg, -, -, -⟩ := hVG.1.2.2.2 M hMmax
  obtain ⟨hreg', nb', hnb', -⟩ := hW'.2.2.2 M' hM'
  have hfracS : ∀ (N : Ideal (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m)), N.IsPrime →
      ∀ x ∈ K, ∃ a ∈ localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) N, ∃ b ∈ localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n m) N, b ≠ 0 ∧ x = a / b := by
    intro N hN x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, mem_localizationAt_kummerNormalization K A q hq hAK n m N hN a ha, b, mem_localizationAt_kummerNormalization K A q hq hAK n m N hN b hb, hb0, rfl⟩
  have hfracS' : ∀ x ∈ K, ∃ a ∈ localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m) M', ∃ b ∈ localizationAt (Statement.RationalCharts.kummerNormalization K (localizationAt A q) n' m) M',
      b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, mem_localizationAt_kummerNormalization K A q hq hAK n' m M' hM'.isPrime a ha, b,
      mem_localizationAt_kummerNormalization K A q hq hAK n' m M' hM'.isPrime b hb, hb0, rfl⟩
  have hup := (hT E K F _ S'' h1 hAlg (hfracS M hMmax.isPrime) hft hreg hreg'' hl1 he1 r nb).1 hgg
  let u : Fin r → S'' := fun i => ⟨ups i, (hupsU i).1⟩
  have hu : ∀ i, IsUnit (u i) := fun i =>
    ⟨⟨u i, ⟨(ups i)⁻¹, (hupsU i).2.2⟩, Subtype.ext (mul_inv_cancel₀ (hupsU i).2.1),
      Subtype.ext (inv_mul_cancel₀ (hupsU i).2.1)⟩, rfl⟩
  have hx : (fun i => Subalgebra.inclusion h2 (nb' i)) = fun i => u i * Subalgebra.inclusion h1 (nb i) := by
    funext i
    apply Subtype.ext
    show ((nb' i : _) : E) = ups i * ((nb i : _) : E)
    rw [hnb' i, hnb i, hn' i]
  have hup' : IsFreeStronglyGoodAt K F S'' (fun i => Subalgebra.inclusion h2 (nb' i)) := by
    rw [hx, isFreeStronglyGoodAt_units_mul_iff K F S'' _ u hu]; exact hup
  exact ⟨nb', hnb', (hT E K F _ S'' h2 hAlg hfracS' hft' hreg' hreg'' hl2 he2 r nb').2 hup'⟩

end Red

end Foliation.AllRanks.Local.Slicing
