import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.ReducedFiberCharts
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FlatPullbackGenericPoints

lemma germ_appLE {X Y : Scheme.{u}} (φ : X ⟶ Y) (O : Y.Opens) (V : X.Opens) (hle : V ≤ φ ⁻¹ᵁ O) (r : X)
    (hr : r ∈ V) (t : Γ(Y, O)) :
    X.presheaf.germ V r hr ((φ.appLE O V hle).hom t) =
      (φ.stalkMap r).hom (Y.presheaf.germ O (φ r) (show φ r ∈ O from hle hr) t) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem iInf_ker_le_bot_locally (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Flat f] [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] (ξ : X) (hred : IsReduced (f.fiber ξ)) (g : Z ⟶ X) (a : P ⟶ Z) (q : P ⟶ X')
    (sq : IsPullback a q g f) (hg : ∀ z : Z, g z = ξ) (ι : Type u) (x : ι → X')
    (hcov : ∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') (p0 : P) :
    ∃ O : P.affineOpens, p0 ∈ (O : P.Opens) ∧
      (⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i)))).ideal O ≤ ⊥ := by
  classical
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ξ) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hw : g (a p0) = f (q p0) := by
    have := congr(($(sq.w)).base p0)
    simpa using this
  have haU : a p0 ∈ g ⁻¹ᵁ U := by
    show g (a p0) ∈ U
    rw [hg]; exact hξU
  have hqU : q p0 ∈ f ⁻¹ᵁ U := by
    show f (q p0) ∈ U
    rw [← hw, hg]; exact hξU
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWU⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open haU (g ⁻¹ᵁ U).isOpen
  replace hW : IsAffineOpen W := hW
  replace hWU : W ≤ g ⁻¹ᵁ U := hWU
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVU⟩ :=
    X'.isBasis_affineOpens.exists_subset_of_mem_open hqU (f ⁻¹ᵁ U).isOpen
  replace hV : IsAffineOpen V := hV
  replace hVU : V ≤ f ⁻¹ᵁ U := hVU
  letI : Algebra Γ(X, U) Γ(Z, W) := (g.appLE U W hWU).hom.toAlgebra
  letI : Algebra Γ(X, U) Γ(X', V) := (f.appLE U V hVU).hom.toAlgebra
  have e1 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(Z, W))) ≫ hU.fromSpec = hW.fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g hU hW hWU
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) Γ(X', V))) ≫ hU.fromSpec = hV.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU
  set ψ := tensorChart sq Γ(X, U) Γ(Z, W) Γ(X', V) hU.fromSpec hW.fromSpec hV.fromSpec e1 e2 with hψ
  let O : P.affineOpens := ⟨ψ.opensRange, isAffineOpen_opensRange ψ⟩
  refine ⟨O, ?_, ?_⟩
  · exact mem_range_tensorChart sq _ _ _ _ _ _ e1 e2 p0 (by rw [hW.range_fromSpec]; exact hpW)
      (by rw [hV.range_fromSpec]; exact hpV)
  intro t ht
  rw [Ideal.mem_bot]
  have hti : ∀ i, t ∈ (Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i)))).ideal O :=
    fun i => Scheme.IdealSheafData.le_def.mp (iInf_le _ i) O ht
  have hle : (⊤ : (Spec (.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V)))).Opens) ≤ ψ ⁻¹ᵁ (O : P.Opens) := by
    intro z _
    exact ⟨z, rfl⟩
  set y : Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V) := (Scheme.ΓSpecIso (CommRingCat.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V)))).hom.hom ((ψ.appLE O ⊤ hle).hom t) with hy
  have hstalk : ∀ pt : Spec (CommRingCat.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))), (ψ.stalkMap pt).hom (P.presheaf.germ O (ψ pt) (hle (show pt ∈ ⊤ from trivial)) t) =
      StructureSheaf.toStalk (CommRingCat.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))) pt y := by
    intro pt
    rw [← germ_appLE ψ O ⊤ hle pt trivial t, ← germ_top_spec_eq_toStalk]
    congr 1
    simp [hy]
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsNoetherianRing Γ(X', V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : Module.Flat Γ(X, U) Γ(X', V) := HasRingHomProperty.appLE @Flat f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  have hM : ∀ Q : Ideal Γ(Z, W), Q.IsPrime →
      Q.comap (algebraMap Γ(X, U) Γ(Z, W)) = (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal := by
    intro Q hQ
    have h1 := (map_fromSpec (f := g) (hU := hU) (hV := hW) (hVU := hWU) ⟨Q, hQ⟩).symm
    rw [hg] at h1
    exact (fromSpec_eq_iff (hU := hU) (hξU := hξU) _).mp h1
  have hy0 : y = 0 := by
    refine tensor_eq_zero_of_annihilated_at_minimal_primes (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal hM
      (isReduced_fiber_chart (f := f) (hU := hU) (hξU := hξU) (hV := hV) (hVU := hVU) hred) y ?_
    intro Q' hQ' hmin
    obtain ⟨h1, h2⟩ := generic_of_mem_minimalPrimes (f := f) (hU := hU) (hξU := hξU) (hV := hV)
      (hVU := hVU) _ hmin
    obtain ⟨i, hi⟩ := hcov _ h1 h2
    let pt : Spec (CommRingCat.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))) := ⟨Q', hQ'⟩
    have hq : q (ψ pt) = x i := by
      rw [hi]
      change (ψ ≫ q).base pt = _
      rw [hψ, tensorChart_comp_snd]
      rfl
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q)
      (g := X'.fromSpecStalk (x i)) (ψ pt) (IsLocalRing.closedPoint _)
      (by rw [Scheme.fromSpecStalk_closedPoint, hq])
    have hgerm0 : P.presheaf.germ O (ψ pt) (hle (show pt ∈ ⊤ from trivial)) t = 0 := by
      have key : ∀ (p : P) (hp : p ∈ (O : P.Opens)), p = pullback.fst q (X'.fromSpecStalk (x i)) z →
          P.presheaf.germ O p hp t = 0 := by
        rintro p hp rfl
        exact germ_eq_zero_of_mem_ker _ O t (hti i) z hp
      exact key _ _ hz.symm
    have h0 : StructureSheaf.toStalk (CommRingCat.of (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))) pt y = 0 := by
      rw [← hstalk, hgerm0]
      exact map_zero _
    haveI := StructureSheaf.IsLocalization.to_stalk (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V)) pt
    obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff pt.asIdeal.primeCompl
      ((Spec.structureSheaf (Γ(Z, W) ⊗[Γ(X, U)] Γ(X', V))).presheaf.stalk pt) y).mp h0
    exact ⟨s, hs, hsy⟩
  refine TopCat.Presheaf.section_ext P.sheaf _ t 0 ?_
  intro p' hp'
  obtain ⟨pt, hpt⟩ : ∃ pt, ψ pt = p' := id hp'
  subst hpt
  have h0 : P.presheaf.germ O (ψ pt) hp' t = 0 := by
    apply stalkMap_injective_of_flat ψ pt
    rw [RingHom.map_zero]
    exact (hstalk pt).trans (by rw [hy0]; exact map_zero _)
  exact h0.trans (map_zero _).symm

end Desingularization.FunctorialResolution.FlatPullbackGenericPoints
