import Mathlib

open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

theorem isIntegrallyClosed_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsIntegrallyClosed B] : IsIntegrallyClosed A := by
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  let ψ : FractionRing A →+* FractionRing B := IsFractionRing.map hinj
  have hψ : ∀ a : A, ψ (algebraMap A (FractionRing A) a) = algebraMap B (FractionRing B) (algebraMap A B a) := fun a =>
    IsLocalization.map_eq _ a
  have hint : IsIntegral B (ψ x) := hx.map_of_comp_eq (algebraMap A B) ψ (RingHom.ext fun a => (hψ a).symm)
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff (FractionRing B)).1 inferInstance hint
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : algebraMap A (FractionRing A) b ≠ 0 := by
    simpa using (IsFractionRing.injective A (FractionRing A)).ne hb0
  have hb2 : algebraMap B (FractionRing B) (algebraMap A B b) ≠ 0 := by
    rw [← hψ]; exact (map_ne_zero ψ).2 hb1
  have h1 : algebraMap A B a = c * algebraMap A B b := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hc, map_div₀, hψ, hψ, div_mul_cancel₀ _ hb2]
  have h2 : a ∈ (Ideal.span {b} : Ideal A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b}), Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton']
    exact ⟨c, h1.symm⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
  refine ⟨d, ?_⟩
  rw [← hd, map_mul, mul_div_assoc, div_self hb1, mul_one]

section
variable {X : Scheme.{u}} {h : ℕ} (q : Fin h → X.IdealSheafData)

theorem ideal_eq_top_of_forall_notMem_support (I : X.IdealSheafData) (U : X.affineOpens) (hU : ∀ y ∈ U.1, y ∉ I.support) : I.ideal U = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let P : PrimeSpectrum Γ(X, U.1) := ⟨m, hm.isPrime⟩
  have hy : U.2.fromSpec P ∈ U.1 := by
    show U.2.fromSpec P ∈ (U.1 : Set X)
    rw [← U.2.range_fromSpec]
    exact Set.mem_range_self P
  refine hU _ hy ((Scheme.IdealSheafData.mem_support_iff_of_mem hy).2 ?_)
  have h1 : U.2.fromSpec P ∈ U.2.fromSpec '' PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U.1)) := Set.mem_image_of_mem _ hle
  rw [U.2.fromSpec_image_zeroLocus] at h1
  exact h1.1

theorem ideal_eq_bot_of_forall_ne_notMem_support (hq : (⨅ l, q l) = ⊥) (i : Fin h) (U : X.affineOpens)
    (hU : ∀ l, l ≠ i → ∀ y ∈ U.1, y ∉ (q l).support) : (q i).ideal U = ⊥ := by
  have h1 : (⨅ l, q l).ideal U = ⨅ l, (q l).ideal U := by
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  rw [hq, Scheme.IdealSheafData.ideal_bot] at h1
  refine le_antisymm ?_ bot_le
  have h2 : (q i).ideal U ≤ ⨅ l, (q l).ideal U := le_iInf fun l => by
    by_cases hl : l = i
    · rw [hl]
    · rw [ideal_eq_top_of_forall_notMem_support (q l) U (hU l hl)]; exact le_top
  rw [← h1] at h2
  exact h2

theorem stalkMap_bijective_of_forall_ne_notMem_support (hq : (⨅ l, q l) = ⊥) (i : Fin h) (x : (q i).subscheme)
    (hx : ∀ l, l ≠ i → (q i).subschemeι x ∉ (q l).support) : Function.Bijective ((q i).subschemeι.stalkMap x).hom := by
  refine ⟨?_, (q i).subschemeι.stalkMap_surjective x⟩
  set ι := (q i).subschemeι with hι
  have hC : IsClosed (⋃ l : {l : Fin h // l ≠ i}, ((q l.1).support : Set X)) :=
    isClosed_iUnion_of_finite fun l => (q l.1).support.isClosed
  let V : X.Opens := ⟨(⋃ l : {l : Fin h // l ≠ i}, ((q l.1).support : Set X))ᶜ, hC.isOpen_compl⟩
  have hV : ∀ y ∈ V, ∀ l, l ≠ i → y ∉ (q l).support := fun y hy l hl hyl => hy (Set.mem_iUnion.2 ⟨⟨l, hl⟩, hyl⟩)
  have hxV : ι x ∈ V := fun hh => by
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hh
    exact hx l.1 l.2 hl
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨W₀, hW₀, hxW₀, a, rfl⟩ := X.presheaf.exists_le_germ_eq s hxV
  have e1 : (ι.stalkMap x).hom ((X.presheaf.germ W₀ (ι x) hxW₀).hom a) =
      ((q i).subscheme.presheaf.germ (ι ⁻¹ᵁ W₀) x hxW₀).hom ((ι.app W₀).hom a) := Scheme.Hom.germ_stalkMap_apply ι W₀ x hxW₀ a
  have e2 : ((q i).subscheme.presheaf.germ (ι ⁻¹ᵁ W₀) x hxW₀).hom ((ι.app W₀).hom a) =
      ((q i).subscheme.presheaf.germ (ι ⁻¹ᵁ W₀) x hxW₀).hom 0 := by rw [← e1, map_zero]; exact hs
  obtain ⟨T, hxT, iU, iV, hT⟩ := (q i).subscheme.presheaf.germ_eq x hxW₀ hxW₀ _ _ e2
  obtain ⟨T', hT'o, hT'⟩ := ι.isEmbedding.isInducing.isOpen_iff.1 T.2
  have hxT' : ι x ∈ W₀ ⊓ (⟨T', hT'o⟩ : X.Opens) := ⟨hxW₀, by
    have : x ∈ ι ⁻¹' T' := by rw [hT']; exact hxT
    exact this⟩
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset hxT'
  have hWW₀ : W ≤ W₀ := fun y hy => (hsub hy).1
  have hPreimageLE : ι ⁻¹ᵁ W ≤ T := fun z hz => by
    have : z ∈ ι ⁻¹' T' := (hsub hz).2
    rw [hT'] at this
    exact this
  have hbot := ideal_eq_bot_of_forall_ne_notMem_support q hq i ⟨W, hW⟩ fun l hl y hy => hV y (hW₀ (hWW₀ hy)) l hl
  have e3 : (ι.app W).hom ((X.presheaf.map (homOfLE hWW₀).op).hom a) = 0 := by
    have n1 := congrArg (fun m => m.hom a) (ι.naturality (homOfLE hWW₀).op)
    have n2 : ((q i).subscheme.presheaf.map ((TopologicalSpace.Opens.map ι.base).map (homOfLE hWW₀)).op).hom ((ι.app W₀).hom a) =
        ((q i).subscheme.presheaf.map (homOfLE hPreimageLE).op).hom (((q i).subscheme.presheaf.map iU.op).hom ((ι.app W₀).hom a)) := by
      have n3 : (q i).subscheme.presheaf.map ((TopologicalSpace.Opens.map ι.base).map (homOfLE hWW₀)).op =
          (q i).subscheme.presheaf.map iU.op ≫ (q i).subscheme.presheaf.map (homOfLE hPreimageLE).op := by
        rw [← Functor.map_comp]; rfl
      rw [n3]; rfl
    refine n1.trans (n2.trans ?_)
    erw [hT]
    simp
  have e4 : (X.presheaf.map (homOfLE hWW₀).op).hom a = 0 := by
    have : (X.presheaf.map (homOfLE hWW₀).op).hom a ∈ (q i).ideal ⟨W, hW⟩ := by
      rw [← (q i).ker_subschemeι_app ⟨W, hW⟩]
      exact e3
    rwa [hbot] at this
  have e5 := X.presheaf.germ_res_apply (homOfLE hWW₀) (ι x) hxW a
  rw [← e5]
  erw [e4]
  exact map_zero _

end

end Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
