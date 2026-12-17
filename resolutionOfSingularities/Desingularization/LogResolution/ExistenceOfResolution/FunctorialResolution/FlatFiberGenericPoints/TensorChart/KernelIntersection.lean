import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.Basic
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.LocalVanishing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.MinimalPrimesOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.ReducedResidueFiber
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.KernelIntersection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_appLE_eq_stalkMap_germ {X Y : Scheme.{u}} (φ : X ⟶ Y) (O : Y.Opens) (V : X.Opens) (hle : V ≤ φ ⁻¹ᵁ O) (r : X)
    (hr : r ∈ V) (t : Γ(Y, O)) :
    X.presheaf.germ V r hr ((φ.appLE O V hle).hom t) =
      (φ.stalkMap r).hom (Y.presheaf.germ O (φ r) (show φ r ∈ O from hle hr) t) := by
  rw [Scheme.Hom.germ_stalkMap_apply φ O r (hle hr) t]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.exists_affine_iInf_ker_ideal_le_bot (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Flat f] [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] (ξ : X) (hred : IsReduced (f.fiber ξ)) (g : Z ⟶ X) (a : P ⟶ Z) (q : P ⟶ X')
    (sq : IsPullback a q g f) (hg : ∀ z : Z, g z = ξ) (ι : Type u) (x : ι → X')
    (hcov : ∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') (p0 : P) :
    ∃ O : P.affineOpens, p0 ∈ (O : P.Opens) ∧
      (⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i)))).ideal O ≤ ⊥ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hfq : f (q p0) = ξ := by rw [← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply, hg]
  obtain ⟨_, ⟨V, hV, rfl⟩, hqV, hVU⟩ := X'.isBasis_affineOpens.exists_subset_of_mem_open
    (show q p0 ∈ ((f ⁻¹ᵁ U : X'.Opens) : Set X') from show f (q p0) ∈ U from hfq ▸ hξU) (f ⁻¹ᵁ U).isOpen
  replace hV : IsAffineOpen V := hV
  replace hVU : V ≤ f ⁻¹ᵁ U := hVU
  obtain ⟨_, ⟨W, hW, rfl⟩, haW, hWU⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show a p0 ∈ ((g ⁻¹ᵁ U : Z.Opens) : Set Z) from show g (a p0) ∈ U from (hg (a p0)) ▸ hξU) (g ⁻¹ᵁ U).isOpen
  replace hW : IsAffineOpen W := hW
  replace hWU : W ≤ g ⁻¹ᵁ U := hWU
  have hflD : (f.appLE U V hVU).hom.Flat := HasRingHomProperty.appLE @Flat f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  let _ : Algebra Γ(X, U) Γ(X', V) := (f.appLE U V hVU).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(Z, W) := (g.appLE U W hWU).hom.toAlgebra
  have : Module.Flat Γ(X, U) Γ(X', V) := hflD
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsNoetherianRing Γ(X', V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(Z, W))) ≫ hU.fromSpec = hW.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hW hWU
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X', V))) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  set ch := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sq Γ(X, U) Γ(Z, W) Γ(X', V) hU.fromSpec hW.fromSpec hV.fromSpec e1 e2 with hch
  let R : CommRingCat.{u} := .of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))
  let O : P.affineOpens := ⟨ch.opensRange, by exact isAffineOpen_opensRange ch⟩
  refine ⟨O, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.mem_range_tensorChart sq _ _ _ _ _ _ e1 e2 p0 (by rw [hW.range_fromSpec]; exact haW)
      (by rw [hV.range_fromSpec]; exact hqV)
  intro t ht
  rw [Ideal.mem_bot]
  have hti : ∀ i, t ∈ (Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i)))).ideal O :=
    fun i => (iInf_le (fun i => Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i)))) i) O ht
  have hgerm : ∀ (p : P) (hp : p ∈ (O : P.Opens)) (i : ι), q p = x i → P.presheaf.germ O p hp t = 0 := by
    intro p hp i hpi
    have hs : q p ∈ Set.range (X'.fromSpecStalk (x i)) := by
      rw [Scheme.range_fromSpecStalk, hpi]; exact specializes_rfl
    obtain ⟨s, hs⟩ := hs
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := X'.fromSpecStalk (x i)) p s hs.symm
    subst hz1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_eq_zero_of_mem_ker_of_flat _ O t (hti i) z hp
  have hle : (⊤ : (Spec R).Opens) ≤ ch ⁻¹ᵁ (O : P.Opens) := by
    show ⊤ ≤ ch ⁻¹ᵁ ch.opensRange
    rw [Scheme.Hom.preimage_opensRange]
  set u := (ch.appLE O ⊤ hle).hom t with hu
  set y : Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V) := (Scheme.ΓSpecIso R).hom.hom u with hy
  have huy : u = (Scheme.ΓSpecIso R).inv.hom y := by
    rw [hy]; exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso R) u).symm
  have hgu : ∀ r : Spec R, (Spec R).presheaf.germ ⊤ r trivial u =
      (ch.stalkMap r).hom (P.presheaf.germ O (ch r) (hle trivial) t) := fun r => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_appLE_eq_stalkMap_germ ch O ⊤ hle r trivial t
  have hy0 : y = 0 := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.eq_zero_of_locally_zero_at_minimal_primes (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.isReduced_residueField_tensor_of_fiber f hU hξU hV hVU hred) y ?_
    · intro Pm hPm
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.apply_fromSpec_eq_fromSpec_appLE g hU hW hWU (PrimeSpectrum.mk Pm hPm)
      rw [hg] at h1
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.fromSpec_eq_iff_asIdeal_eq hU hξU _).mp h1.symm
    · intro 𝔓 h𝔓 hQ
      let r : Spec R := PrimeSpectrum.mk 𝔓 h𝔓
      have hQp : (𝔓.comap (Algebra.TensorProduct.includeRight : Γ(X', V) →ₐ[Γ(X, U)] _).toRingHom).IsPrime :=
        Ideal.comap_isPrime _ _
      obtain ⟨hgen1, hgen2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.maximal_in_fiber_of_mem_minimalPrimes f hU hξU hV hVU _ hQ
      obtain ⟨i, hi⟩ := hcov _ hgen1 hgen2
      have hqr : q (ch r) = x i := by
        rw [hi, ← Scheme.Hom.comp_apply, hch, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart_comp_snd, Scheme.Hom.comp_apply]
        rfl
      have hz := hgerm (ch r) (hle trivial) i hqr
      have h0 : StructureSheaf.toStalk R r y = 0 := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_top_spec_eq_toStalk, ← huy, hgu, hz]
        exact map_zero _
      let _ : Algebra R ((Spec R).presheaf.stalk r) := StructureSheaf.stalkAlgebra R r
      have : IsLocalization.AtPrime ((Spec R).presheaf.stalk r) r.asIdeal := StructureSheaf.IsLocalization.to_stalk R r
      obtain ⟨⟨m, hm⟩, hmy⟩ := (IsLocalization.map_eq_zero_iff r.asIdeal.primeCompl
        ((Spec R).presheaf.stalk r) y).mp h0
      exact ⟨m, hm, hmy⟩
  have hu0 : u = 0 := by rw [huy, hy0, map_zero]
  refine TopCat.Presheaf.section_ext P.sheaf O t 0 fun p hp => ?_
  change P.presheaf.germ O p hp t = P.presheaf.germ O p hp 0
  rw [map_zero]
  obtain ⟨r, rfl⟩ := hp
  apply (ConcreteCategory.bijective_of_isIso (ch.stalkMap r)).1
  rw [map_zero]
  have := hgu r
  rw [hu0, map_zero] at this
  exact this.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.KernelIntersection
