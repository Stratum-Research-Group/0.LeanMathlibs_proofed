import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FunctionFieldModels.CotangentRank
import Desingularization.LogResolution.LogChartAlgebra.DimensionFormula
open IsLocalRing TensorProduct KaehlerDifferential Module

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

namespace KaehlerDifferentialPBasis

variable (p : ℕ) [hp : Fact p.Prime]

theorem kerCotangentToTensor_injective_of_isPBasis (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) :
    Function.Injective (kerCotangentToTensor ℤ B (ResidueField B)) := by
  let _ : Algebra (ZMod p) (ResidueField B) := ZMod.algebra (ResidueField B) p
  have : IsScalarTower (ZMod p) B (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [RingHom.ext_zmod (algebraMap (ZMod p) (ResidueField B))
        ((algebraMap B (ResidueField B)).comp (algebraMap (ZMod p) B))]
      rfl
  have : Algebra.FormallySmooth (ZMod p) (ResidueField B) := hFS (ResidueField B) t ht
  have hs : Function.Surjective (algebraMap B (ResidueField B)) := Ideal.Quotient.mk_surjective
  set f : B →ₐ[ZMod p] ResidueField B := IsScalarTower.toAlgHom (ZMod p) B (ResidueField B)
  have hsq : Function.Surjective f.kerSquareLift := by
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ y, f.kerSquareLift_mk y⟩
  have hnil : IsNilpotent (RingHom.ker f.kerSquareLift) := by
    refine ⟨2, ?_⟩
    have h1 := AlgHom.ker_kerSquareLift f
    have h2 : RingHom.ker f.kerSquareLift = RingHom.ker f.kerSquareLift.toRingHom := rfl
    rw [h2, h1, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (ZMod p) (ResidueField B)) f.kerSquareLift
    hsq hnil
  have hg : f.kerSquareLift.comp g = AlgHom.id (ZMod p) (ResidueField B) :=
    Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  let g' : ResidueField B →ₐ[ℤ] B ⧸ RingHom.ker (algebraMap B (ResidueField B)) ^ 2 :=
    (g.toRingHom : ResidueField B →+* B ⧸ RingHom.ker (algebraMap B (ResidueField B)) ^ 2).toIntAlgHom
  have hg' : (IsScalarTower.toAlgHom ℤ B (ResidueField B)).kerSquareLift.comp g' =
      AlgHom.id ℤ (ResidueField B) := by
    ext x
    have hx := AlgHom.congr_fun hg x
    rw [AlgHom.comp_apply, AlgHom.id_apply] at hx
    exact hx
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := ℤ) hs).symm ⟨g', hg'⟩
  exact Function.LeftInverse.injective (g := l) (fun x => by
    have := LinearMap.congr_fun hl x
    rwa [LinearMap.comp_apply, LinearMap.id_apply] at this)

theorem finrank_residueField_tensor_kaehlerDifferential (hFS : FormallySmoothOfPBasis.{u} p) (B : Type u) [CommRing B] [IsLocalRing B]
    [CharP (ResidueField B) p] [Algebra (ZMod p) B] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ResidueField B) (ht : IsPBasis p t) [Module.Finite B Ω[B⁄ℤ]] :
    finrank (ResidueField B) (ResidueField B ⊗[B] Ω[B⁄ℤ]) =
      finrank (ResidueField B) (CotangentSpace B) + finrank (ResidueField B) Ω[ResidueField B⁄ℤ] :=
  Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.finrank_eq_finrank_cotangentSpace_add_of_eq_maximalIdeal _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.ker_algebraMap_residueField B) (kerCotangentToTensor ℤ B (ResidueField B))
    (mapBaseChange ℤ B (ResidueField B)) (kerCotangentToTensor_injective_of_isPBasis p hFS B t ht)
    (exact_kerCotangentToTensor_mapBaseChange ℤ B _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))
    (mapBaseChange_surjective ℤ B _ (Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.algebraMap_residueField_surjective B))

omit hp in
theorem finrank_kaehlerDifferential_of_hasPDegree [Fact p.Prime] (K : Type u) [CommRing K] [CharP K p] [Nontrivial K] (n : ℕ)
    (h : HasPDegree p K n) : finrank K Ω[K⁄ℤ] = n ∧ Module.Finite K Ω[K⁄ℤ] := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨b, -⟩ := kaehlerBasisOfPBasis p K t ht
  exact ⟨by rw [Module.finrank_eq_card_basis b, Fintype.card_fin], Module.Finite.of_basis b⟩

theorem finite_kaehlerDifferential_of_hasPDegree (k A : Type u) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (e : ℕ) (hk : HasPDegree p k e) : Module.Finite A Ω[A⁄ℤ] := by
  have : Module.Finite k Ω[k⁄ℤ] := (finrank_kaehlerDifferential_of_hasPDegree p k e hk).2
  exact Module.Finite.of_exact (KaehlerDifferential.exact_mapBaseChange_map ℤ k A)
    (KaehlerDifferential.map_surjective ℤ k A)

omit hp in
theorem finite_kaehlerDifferential_of_isLocalization (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] [Module.Finite A Ω[A⁄ℤ]] : Module.Finite B Ω[B⁄ℤ] := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  exact Module.Finite.equiv (tensorKaehlerEquivOfFormallyEtale ℤ A B)

omit hp in
theorem exists_generators_iff_finrank_residueField_tensor_le {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B] (q : Ideal A) [q.IsPrime]
    [IsLocalization.AtPrime B q] {MA MB : Type u} [AddCommGroup MA] [Module A MA] [AddCommGroup MB] [Module A MB]
    [Module B MB] [IsScalarTower A B MB] [Module.Finite A MA] [Module.Finite B MB] (f : MA →ₗ[A] MB)
    [IsLocalizedModule q.primeCompl f] (D : ℕ) :
    (∃ (s : A) (g : Fin D → MA), s ∉ q ∧ ∀ ω : MA, s • ω ∈ Submodule.span A (Set.range g)) ↔
      finrank (ResidueField B) (ResidueField B ⊗[B] MB) ≤ D := by
  constructor
  · rintro ⟨s, g, hs, hg⟩
    have hspan : Submodule.span B (Set.range (f ∘ g)) = ⊤ := by
      rw [Set.range_comp, ← Submodule.localized'_span B q.primeCompl f, eq_top_iff]
      rintro y -
      obtain ⟨⟨ω, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective q.primeCompl f y
      refine (Submodule.mem_localized' _ _ _ _ _).mpr ⟨s • ω, hg ω, ⟨s, hs⟩ * t, ?_⟩
      have := IsLocalizedModule.mk'_cancel_left f ω (⟨s, hs⟩ : q.primeCompl) t
      rw [Submonoid.smul_def] at this
      exact this
    have htop : Submodule.span (ResidueField B)
        (Set.range ((TensorProduct.mk B (ResidueField B) MB 1) ∘ f ∘ g)) = ⊤ := by
      have h1 := (IsLocalRing.map_tensorProduct_mk_eq_top (N := Submodule.span B (Set.range (f ∘ g)))).mpr hspan
      rw [Submodule.map_span, ← Set.range_comp] at h1
      rw [← Submodule.restrictScalars_eq_top_iff B, eq_top_iff, ← h1]
      exact Submodule.span_le_restrictScalars B (ResidueField B) _
    have := finrank_range_le_card (R := ResidueField B) ((TensorProduct.mk B (ResidueField B) MB 1) ∘ f ∘ g)
    unfold Set.finrank at this
    rwa [htop, finrank_top, Fintype.card_fin] at this
  · intro hle
    set r := finrank (ResidueField B) (ResidueField B ⊗[B] MB) with hr
    let b := Module.finBasis (ResidueField B) (ResidueField B ⊗[B] MB)
    have hsurj : Function.Surjective (TensorProduct.mk B (ResidueField B) MB 1) :=
      TensorProduct.mk_surjective B MB (ResidueField B) Ideal.Quotient.mk_surjective
    choose x hx using fun i => hsurj (b i)
    have hsp : Submodule.span B (Set.range x) = ⊤ :=
      IsLocalRing.span_eq_top_of_tmul_eq_basis (R := B) x b (fun i => hx i)
    choose ms hms using fun i => IsLocalizedModule.mk'_surjective q.primeCompl f (x i)
    let g : Fin D → MA := fun j => if h : (j : ℕ) < r then (ms ⟨j, h⟩).1 else 0
    have hloc : (Submodule.span A (Set.range g)).localized' B q.primeCompl f = ⊤ := by
      rw [eq_top_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (Submodule.mem_localized' _ _ _ _ _).mpr ⟨(ms i).1, ?_, (ms i).2, hms i⟩
      refine Submodule.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hle⟩, ?_⟩
      have hi : (i : ℕ) < r := i.2
      simp [g, hi]
    obtain ⟨n, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := MA)
    have hu : ∀ k, ∃ u : A, u ∉ q ∧ u • y k ∈ Submodule.span A (Set.range g) := fun k => by
      have hk : f (y k) ∈ (Submodule.span A (Set.range g)).localized' B q.primeCompl f := by
        rw [hloc]; exact Submodule.mem_top
      obtain ⟨m, hm, s, hsm⟩ := (Submodule.mem_localized' _ _ _ _ _).mp hk
      rw [← IsLocalizedModule.mk'_one q.primeCompl f (y k), IsLocalizedModule.mk'_eq_mk'_iff] at hsm
      obtain ⟨c, hc⟩ := hsm
      refine ⟨(c * s : q.primeCompl), (c * s : q.primeCompl).2, ?_⟩
      have : ((c * s : q.primeCompl) : A) • y k = (c : A) • m := by
        rw [one_smul] at hc
        rw [Submonoid.coe_mul, mul_smul, ← Submonoid.smul_def, ← Submonoid.smul_def, hc, Submonoid.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hm
    choose u hu1 hu2 using hu
    refine ⟨∏ k, u k, g, ?_, ?_⟩
    · rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨k, -, hk⟩
      exact hu1 k hk
    · intro ω
      have hω : ω ∈ Submodule.span A (Set.range y) := by rw [hy]; exact Submodule.mem_top
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_smul]
        exact Submodule.smul_mem _ _ (hu2 k)
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem dimensionFormula (k : Type u) [Field k] : Desingularization.LogResolution.BirationalAlgebra.LogCharts.DimensionFormula k := by
  intro A _ _ _ _ n hn q hq
  obtain ⟨s, hsd, hst⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k A
  obtain ⟨e, hed, het⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k (A ⧸ q)
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hst] at hn
  have hsn : s = n := by exact_mod_cast hn
  have key := Desingularization.LogResolution.BirationalAlgebra.LogCharts.DimensionFormula.height_add_ringKrullDim_quotient k s A hsd q
  rw [hed] at key
  have key' : q.height + (e : ℕ∞) = (s : ℕ∞) := by exact_mod_cast key
  have hne : q.height ≠ ⊤ := by
    intro h
    rw [h, top_add] at key'
    exact ENat.top_ne_natCast s key'
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hh] at key'
  have hsum : h + e = s := by exact_mod_cast key'
  exact ⟨h, e, hh.symm, by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, het], by omega⟩

end KaehlerDifferentialPBasis

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
