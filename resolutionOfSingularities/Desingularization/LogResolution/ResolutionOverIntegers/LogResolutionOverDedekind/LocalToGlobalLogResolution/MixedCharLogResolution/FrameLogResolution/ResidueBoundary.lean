import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomiallyGenerated
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_normalization (S : Subalgebra k K) : S ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral S x from
    (show algebraMap S K ⟨x, hx⟩ = x from rfl) ▸ isIntegral_algebraMap)

theorem spanIn_spanIn_normalization_subset (S : Subalgebra k K) (X : Set K) :
    spanIn S (spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) X) ⊆ spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) X := by
  intro z hz
  refine Submodule.span_induction (p := fun z _ => z ∈ spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) X) (fun x hx => hx)
    (zero_mem (Submodule.span (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) X)) (fun x y _ _ hx hy => add_mem hx hy)
    (fun s x _ hx => ?_) hz
  have e : s • x = (⟨(s : K), le_normalization S s.2⟩ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) • x := by
    simp only [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem residueSubalgebra_localizationAt_mem_spec {KH : Type u} [Field KH] [Algebra k KH] (O : Subalgebra k K)
    (ρ : O →ₐ[k] KH)
    (hres : ∀ x : O, ρ x = 0 → ¬ IsUnitIn O (x : K)) (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime)
    (hle : localizationAt A P ≤ O) : residueSubalgebra O ρ (localizationAt A P) ∈ spec (residueSubalgebra O ρ A) := by
  have hA : A ≤ O := (le_localizationAt A P).trans hle
  let ψ : A →ₐ[k] residueSubalgebra O ρ A := (ρ.comp (Subalgebra.inclusion hA)).codRestrict (residueSubalgebra O ρ A)
    (fun a => Subalgebra.mem_map.2 ⟨Subalgebra.inclusion hA a,
      (show ((Subalgebra.inclusion hA a : O) : K) ∈ A from a.2), rfl⟩)
  have hψ : ∀ a : A, ((ψ a : residueSubalgebra O ρ A) : KH) = ρ ⟨a, hA a.2⟩ := fun a => rfl
  have hsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  have hunit : ∀ b : A, b ∉ P → IsUnitIn O (b : K) := fun b hb =>
    ⟨hA b.2, coe_ne_zero_of_not_mem hb, hle (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))⟩
  have hker : RingHom.ker ψ ≤ P := by
    intro a ha
    by_contra hn
    apply hres ⟨a, hA a.2⟩ _ (hunit a hn)
    have h0 : ψ a = 0 := ha
    rw [← hψ, h0]; rfl
  have hQ : (P.map ψ).IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
  have hmemQ : ∀ b : A, ψ b ∈ P.map ψ → b ∈ P := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 hb
    have h1 : b - a ∈ RingHom.ker ψ := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
    simpa using P.add_mem (hker h1) ha
  have hρb : ∀ b : A, b ∉ P → ρ ⟨b, hA b.2⟩ ≠ 0 := fun b hb h0 => hres _ h0 (hunit b hb)
  refine ⟨P.map ψ, hQ, ?_⟩
  ext y
  rw [mem_localizationAt_iff hQ]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    obtain ⟨a, b, hb, hxab⟩ := (mem_localizationAt_iff hP).1 (show (x : K) ∈ localizationAt A P from hx)
    refine ⟨ψ a, ψ b, fun h => hb (hmemQ b h), ?_⟩
    rw [hψ, hψ, eq_div_iff (hρb b hb), ← map_mul]
    congr 1
    apply Subtype.ext
    show (x : K) * b = a
    rw [hxab, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rintro ⟨a', b', hb', hy⟩
    obtain ⟨a, rfl⟩ := hsurj a'
    obtain ⟨b, rfl⟩ := hsurj b'
    have hb : b ∉ P := fun h => hb' (Ideal.mem_map_of_mem ψ h)
    have hx : (a : K) / b ∈ localizationAt A P := (mem_localizationAt_iff hP).2 ⟨a, b, hb, rfl⟩
    refine Subalgebra.mem_map.2 ⟨⟨(a : K) / b, hle hx⟩, hx, ?_⟩
    rw [hy, hψ, hψ, eq_div_iff (hρb b hb), ← map_mul]
    congr 1
    apply Subtype.ext
    show (a : K) / b * b = a
    rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R0, hR0, hdom, hf⟩
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := F.var
  have hsub' : ∀ A ∈ s, spec A ⊆ F.X := fun A hA => by
    rw [hX]; exact Set.subset_biUnion_of_mem hA
  rw [hX] at hR0
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR0
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hch A hA) (hsub' A hA)
  obtain ⟨P, hP, rfl⟩ := hRA
  rw [hS _ ⟨P, hP, rfl⟩] at hf
  exact hdom.1 (spanIn_subset (fun x hx => le_localizationAt A P (hSA hx)) hf)

theorem boundaryIdealWithDivisors_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := by
  apply spanIn_subset
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (pullback_boundaryIdeal_subset F R ha) hb.1

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]
  {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem residueSubalgebra_mem_closure (h : ComponentSetting p K) {N : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hN : IsOpenSubspace N h.Wa)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hR : R ∈ N) (hRO : R ≤ h.O) : residueSubalgebra h.O h.ρ R ∈ h.closure := by
  obtain ⟨A, hch, ⟨P, hP, rfl⟩, hsub⟩ := hN.2 R hR
  show residueSubalgebra h.O h.ρ (localizationAt A P) ∈ componentClosure h.Wa h.O h.ρ
  exact ⟨A, hch, hsub.trans hN.1, (le_localizationAt A P).trans hRO,
    residueSubalgebra_localizationAt_mem_spec h.O h.ρ (fun x hx => (h.res.2 x).1 hx) A P hP hRO⟩

theorem residueMap_mem_boundaryIdealOnClosure (h : ComponentSetting p K) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ h.Wa)
    (hRO : R ≤ h.O) {f : K}
    (hf : f ∈ pullback h.F.X h.F.π R) (hfO : f ∈ h.O) : h.ρ ⟨f, hfO⟩ ∈ h.boundaryIdealOnClosure (residueSubalgebra h.O h.ρ R) :=
  Submodule.subset_span ⟨⟨f, hfO⟩, R, hR, hRO, hf,
    fun y hy => Subalgebra.mem_map.2 ⟨y, hy, rfl⟩, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter
