import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.CompositionFiniteness.FinitenessOfComposition
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.OfNormalization

open Desingularization.FunctorialResolution.Composition Desingularization.FunctorialResolution.CompositionFiniteness Desingularization.FunctorialResolution.Ingredients

private lemma mk_mem_nonZeroDivisors_of_ker_away {R : Type*} [CommRing R] (e : R) :
    Ideal.Quotient.mk (RingHom.ker (algebraMap R (Localization.Away e))) e ∈
      nonZeroDivisors (R ⧸ RingHom.ker (algebraMap R (Localization.Away e))) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker,
    IsLocalization.map_eq_zero_iff (Submonoid.powers e)] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers e)]
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := hx
  refine ⟨⟨e ^ (n + 1), n + 1, rfl⟩, ?_⟩
  simp only at hm ⊢
  rw [pow_succ, mul_assoc, mul_comm e x]
  exact hm

private lemma mem_nonZeroDivisors_of_span_eq {R : Type*} [CommRing R] {a f : R} (hf : f ∈ nonZeroDivisors R)
    (h : Ideal.span {a} = Ideal.span {f}) : a ∈ nonZeroDivisors R := by
  have hf' : f ∈ Ideal.span {a} := h ▸ Ideal.subset_span rfl
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hf'
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply (mem_nonZeroDivisors_iff_right.mp hf) x
  rw [← hv]
  linear_combination v * hx

private lemma finite_fiber_of_blowup_lift {X X' N B : Scheme.{u}} (ν : N ⟶ X) [IsFinite ν] (c : X.IdealSheafData)
    (b : X' ⟶ X) (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b c) (b₂ : B ⟶ N)
    (hb₂ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b₂ (c.comap ν)) (β : B ⟶ X')
    (hβ : β ≫ b = b₂ ≫ ν) (x' : X') : (⇑β ⁻¹' {x'}).Finite := by
  obtain ⟨U, hxU⟩ := Scheme.exists_affineOpens_mem (b.base x')
  obtain ⟨V₀, g₀, hxV₀, hg₀, hV₀⟩ := hb.1 x'
  obtain ⟨r, hrle, hxr⟩ := V₀.2.exists_basicOpen_le (V := b ⁻¹ᵁ (U : X.Opens)) ⟨x', hxU⟩ hxV₀
  let V : X'.affineOpens := ⟨X'.basicOpen r, V₀.2.basicOpen r⟩
  obtain ⟨g, -, hV⟩ := exists_generator_basicOpen_of_span (c.comap b) V₀ hg₀ hV₀ r V rfl
  have hVU : (V : X'.Opens) ≤ b ⁻¹ᵁ (U : X.Opens) := hrle
  have hxV : x' ∈ (V : X'.Opens) := hxr
  clear_value V
  clear hrle hxr hg₀ hV₀ hxV₀
  set NU : N.Opens := ν ⁻¹ᵁ (U : X.Opens) with hNU
  obtain ⟨νU, hνU, hνUfin⟩ : ∃ νU : NU.toScheme ⟶ (U : X.Opens).toScheme,
      NU.ι ≫ ν = νU ≫ (U : X.Opens).ι ∧ IsFinite νU :=
    ⟨ν ∣_ (U : X.Opens), (morphismRestrict_ι ν _).symm, inferInstance⟩
  obtain ⟨bV, hbV⟩ : ∃ bV : (V : X'.Opens).toScheme ⟶ (U : X.Opens).toScheme,
      bV ≫ (U : X.Opens).ι = (V : X'.Opens).ι ≫ b :=
    ⟨b.resLE _ _ hVU, Scheme.Hom.resLE_comp_ι _ _⟩
  haveI := hνUfin
  haveI : IsAffine (V : X'.Opens).toScheme := V.2
  haveI : IsAffine (pullback νU bV) := isAffine_of_isAffineHom (pullback.snd νU bV)
  set s : pullback νU bV ⟶ X' := pullback.snd νU bV ≫ (V : X'.Opens).ι with hs
  have hsV : (⊤ : (pullback νU bV).Opens) ≤ s ⁻¹ᵁ (V : X'.Opens) := by
    intro p _
    exact ((pullback.snd νU bV).base p).2
  set R := Γ(pullback νU bV, ⊤) with hR
  set e₀ : R := (s.appLE (V : X'.Opens) ⊤ hsV).hom g with he₀
  have hP : ((c.comap b).comap s).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {e₀} := by
    rw [Scheme.IdealSheafData.comap_ideal_eq_span_image (c.comap b) s V ⟨⊤, isAffineOpen_top _⟩ hsV {g} hV,
      Set.image_singleton]
  set K : Ideal R := RingHom.ker (algebraMap R (Localization.Away e₀)) with hK
  let π : R ⟶ CommRingCat.of (R ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
  obtain ⟨q, hqdef, hqe, hqfin⟩ : ∃ q : Spec (CommRingCat.of (R ⧸ K)) ⟶ pullback νU bV,
      Spec.map π ≫ (pullback νU bV).isoSpec.inv = q ∧
      (Scheme.ΓSpecIso _).hom (q.appTop e₀) = Ideal.Quotient.mk K e₀ ∧ IsFinite q := by
    refine ⟨Spec.map π ≫ (pullback νU bV).isoSpec.inv, rfl, ?_, ?_⟩
    · have h1 : (pullback νU bV).isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso R).hom = 𝟙 _ := by
        rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop]
      have h2 := Scheme.ΓSpecIso_naturality π
      have h3 : ((pullback νU bV).isoSpec.inv.appTop ≫ (Spec.map π).appTop) ≫ (Scheme.ΓSpecIso _).hom = π := by
        rw [Category.assoc, h2, ← Category.assoc, h1, Category.id_comp]
      rw [Scheme.Hom.comp_appTop]
      have h4 := congrArg (fun f => f.hom e₀) h3
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply, π, CommRingCat.hom_ofHom] using h4
    · haveI : IsFinite (Spec.map π) := by
        rw [IsFinite.SpecMap_iff]
        exact RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective
      infer_instance
  have hqnzd : q.appTop e₀ ∈ nonZeroDivisors Γ(Spec (CommRingCat.of (R ⧸ K)), ⊤) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    apply (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ K))).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff_right.mp (mk_mem_nonZeroDivisors_of_ker_away e₀))
    change (Scheme.ΓSpecIso _).hom.hom y * _ = 0
    rw [← hqe, ← map_mul, hy, map_zero]
  have hJ : c.comap (q ≫ s ≫ b) = ((c.comap b).comap s).comap q := by
    rw [← Category.assoc, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  have hD : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      (c.comap (q ≫ s ≫ b)) := by
    intro z
    refine ⟨⟨⊤, isAffineOpen_top _⟩, q.appTop e₀, trivial, hqnzd, ?_⟩
    rw [hJ, Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop, hP, Ideal.map_span, Set.image_singleton]
  have hqν : q ≫ pullback.fst νU bV ≫ NU.ι ≫ ν = q ≫ s ≫ b := by
    rw [hνU, hs, pullback.condition_assoc, hbV, Category.assoc]
  have hcQ : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      ((c.comap ν).comap (q ≫ pullback.fst νU bV ≫ NU.ι)) := by
    rw [← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc]
    rw [hqν]
    exact hD
  obtain ⟨ℓ, hℓ⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb₂ _ hcQ
  have hℓβ : ℓ ≫ β = q ≫ s := by
    refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb hD ?_ (Category.assoc _ _ _)
    rw [Category.assoc, hβ, ← Category.assoc, hℓ]
    simpa only [Category.assoc] using hqν
  
  set W : B.Opens := β ⁻¹ᵁ (V : X'.Opens) with hW
  have hWN : W ≤ b₂ ⁻¹ᵁ NU := by
    intro y hy
    have h2 : b (β y) = ν (b₂ y) := by rw [← Scheme.Hom.comp_apply, hβ, Scheme.Hom.comp_apply]
    show ν (b₂ y) ∈ (U : X.Opens)
    rw [← h2]
    exact hVU hy
  obtain ⟨a, ha⟩ : ∃ a : W.toScheme ⟶ NU.toScheme, a ≫ NU.ι = W.ι ≫ b₂ :=
    ⟨b₂.resLE _ _ hWN, Scheme.Hom.resLE_comp_ι _ _⟩
  obtain ⟨βV, hβV⟩ : ∃ βV : W.toScheme ⟶ (V : X'.Opens).toScheme, βV ≫ (V : X'.Opens).ι = W.ι ≫ β :=
    ⟨β.resLE _ _ le_rfl, Scheme.Hom.resLE_comp_ι _ _⟩
  have hcond : a ≫ νU = βV ≫ bV := by
    rw [← cancel_mono (U : X.Opens).ι, Category.assoc, Category.assoc, ← hνU, hbV, ← Category.assoc a, ha,
      ← Category.assoc βV, hβV, Category.assoc, Category.assoc, hβ]
  let ρ₀ : W.toScheme ⟶ pullback νU bV := pullback.lift a βV hcond
  have hρ₀s : ρ₀ ≫ s = W.ι ≫ β := by rw [hs, pullback.lift_snd_assoc, hβV]
  have hρ₀f : ρ₀ ≫ pullback.fst νU bV ≫ NU.ι = W.ι ≫ b₂ := by rw [pullback.lift_fst_assoc, ha]
  
  have hhV : ∀ O : W.toScheme.Opens, O ≤ (ρ₀ ≫ s) ⁻¹ᵁ (V : X'.Opens) := fun O y _ =>
    hsV (show ρ₀ y ∈ (⊤ : (pullback νU bV).Opens) from trivial)
  set t : Γ(W.toScheme, ⊤) := ((ρ₀ ≫ s).appLE (V : X'.Opens) ⊤ (hhV ⊤)).hom g with ht_def
  have hJW : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      ((c.comap b).comap (ρ₀ ≫ s)) := by
    have : (c.comap b).comap (ρ₀ ≫ s) = ((c.comap ν).comap b₂).comap W.ι := by
      calc (c.comap b).comap (ρ₀ ≫ s) = c.comap ((ρ₀ ≫ s) ≫ b) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = c.comap (W.ι ≫ b₂ ≫ ν) := by rw [hρ₀s, Category.assoc, hβ]
        _ = ((c.comap ν).comap b₂).comap W.ι := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    rw [this]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hb₂.1 W.ι
  have ht : t ∈ nonZeroDivisors Γ(W.toScheme, ⊤) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    apply eq_zero_of_germ_eq_zero ⊤ y
    intro w _
    obtain ⟨O, f, hwO, hf, hO⟩ := hJW w
    have hOg : Ideal.span {((ρ₀ ≫ s).appLE (V : X'.Opens) O (hhV O)).hom g} = Ideal.span {f} := by
      rw [← hO, Scheme.IdealSheafData.comap_ideal_eq_span_image (c.comap b) (ρ₀ ≫ s) V O (hhV O) {g} hV,
        Set.image_singleton]
    have hnz := mem_nonZeroDivisors_of_span_eq hf hOg
    have hres : ((ρ₀ ≫ s).appLE (V : X'.Opens) O (hhV O)).hom g =
        (W.toScheme.presheaf.map (homOfLE (le_top : (O : W.toScheme.Opens) ≤ ⊤)).op).hom t := by
      rw [ht_def, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have hy0 : (W.toScheme.presheaf.map (homOfLE (le_top : (O : W.toScheme.Opens) ≤ ⊤)).op).hom y = 0 := by
      apply (mem_nonZeroDivisors_iff_right.mp hnz)
      rw [hres, ← map_mul, hy, map_zero]
    rw [← TopCat.Presheaf.germ_res_apply W.toScheme.presheaf (homOfLE le_top) w hwO y, hy0, map_zero]
  have hte : ρ₀.appTop.hom e₀ = t := by
    rw [he₀, ht_def, ← CommRingCat.comp_apply]
    show (s.appLE (V : X'.Opens) ⊤ hsV ≫ ρ₀.app ⊤).hom g = _
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  have hker : ∀ x ∈ K, ρ₀.appTop.hom x = 0 := by
    intro x hx
    rw [hK, RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers e₀)] at hx
    obtain ⟨⟨m, n, rfl⟩, hm⟩ := hx
    change e₀ ^ n * x = 0 at hm
    have h1 := congrArg ρ₀.appTop.hom hm
    rw [map_mul, map_pow, map_zero, hte] at h1
    exact (mem_nonZeroDivisors_iff_right.mp (pow_mem ht n)) _ (by rw [mul_comm]; exact h1)
  let θ : CommRingCat.of (R ⧸ K) ⟶ Γ(W.toScheme, ⊤) :=
    CommRingCat.ofHom (Ideal.Quotient.lift K ρ₀.appTop.hom hker)
  let ρ : W.toScheme ⟶ Spec (CommRingCat.of (R ⧸ K)) := W.toScheme.toSpecΓ ≫ Spec.map θ
  have hπθ : π ≫ θ = ρ₀.appTop := by
    ext x
    rfl
  have hρq : ρ ≫ q = ρ₀ := by
    rw [← hqdef]
    show (W.toScheme.toSpecΓ ≫ Spec.map θ) ≫ Spec.map π ≫ (pullback νU bV).isoSpec.inv = ρ₀
    rw [Category.assoc, ← Category.assoc (Spec.map θ), ← Spec.map_comp, hπθ, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]
  have hWc : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor
      ((c.comap ν).comap (W.ι ≫ b₂)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hb₂.1 W.ι
  have hρℓ : ρ ≫ ℓ = W.ι := by
    refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb₂ hWc ?_ rfl
    rw [Category.assoc, hℓ, ← Category.assoc, hρq, hρ₀f]
  
  have hsub : ⇑β ⁻¹' {x'} ⊆ ⇑ℓ '' (⇑(q ≫ s) ⁻¹' {x'}) := by
    intro y hy
    have hy' : β y = x' := hy
    have hyW : y ∈ W := by
      show β y ∈ (V : X'.Opens)
      rw [hy']
      exact hxV
    obtain ⟨yW, hyW'⟩ : y ∈ Set.range W.ι := by rw [Scheme.Opens.range_ι]; exact hyW
    have hℓρ : ℓ (ρ yW) = y := by
      rw [← Scheme.Hom.comp_apply, hρℓ, hyW']
    refine ⟨ρ yW, ?_, hℓρ⟩
    show (q ≫ s) (ρ yW) = x'
    rw [← hℓβ, Scheme.Hom.comp_apply, hℓρ, hy']
  refine Set.Finite.subset (Set.Finite.image _ ?_) hsub
  have hsing : (⇑(V : X'.Opens).ι ⁻¹' {x'}).Finite :=
    Set.Subsingleton.finite (fun u hu v hv => (V : X'.Opens).ι.isOpenEmbedding.injective (hu.trans hv.symm))
  have hpre : ⇑(q ≫ s) ⁻¹' {x'} = ⇑(q ≫ pullback.snd νU bV) ⁻¹' (⇑(V : X'.Opens).ι ⁻¹' {x'}) := by
    ext z
    simp only [hs, Set.mem_preimage, Scheme.Hom.comp_apply]
  rw [hpre]
  haveI := hqfin
  exact (q ≫ pullback.snd νU bV).finite_preimage hsing

set_option maxHeartbeats 1000000 in
theorem isFinite_lift {X X' N W₂ : Scheme.{u}} [IsLocallyNoetherian X] (ν : N ⟶ X) [IsFinite ν]
    (c : X.IdealSheafData) (b : X' ⟶ X) (π₂ : W₂ ⟶ N) (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b c)
    (h₂ : IsNormalizedBlowup π₂ (c.comap ν)) (ν' : W₂ ⟶ X') (hν' : ν' ≫ b = π₂ ≫ ν) : IsFinite ν' := by
  have hcW : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (c.comap (π₂ ≫ ν)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h₂
  obtain ⟨B, b₂, μ, hb₂, hμπ, hμfin, -, -⟩ := h₂
  haveI : IsFinite μ := hμfin
  haveI : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
  haveI : IsProper b := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  haveI : IsProper b₂ := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb₂
  have hcB : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (c.comap (b₂ ≫ ν)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hb₂.1
  obtain ⟨β, hβ⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb (b₂ ≫ ν) hcB
  have hνμβ : ν' = μ ≫ β := by
    refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.hom_ext hb hcW hν' ?_
    rw [Category.assoc, hβ, ← Category.assoc, hμπ]
  haveI : IsProper (β ≫ b) := by rw [hβ]; infer_instance
  haveI : IsProper β := IsProper.of_comp β b
  haveI : LocallyQuasiFinite β := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    exact finite_fiber_of_blowup_lift ν c b hb b₂ hb₂ β hβ
  haveI : IsFinite β := IsFinite.of_isProper_of_locallyQuasiFinite β
  rw [hνμβ]
  infer_instance

theorem dense_preimage_lift {X X' N W₂ : Scheme.{u}} (ν : N ⟶ X) (c : X.IdealSheafData) (b : X' ⟶ X) (π₂ : W₂ ⟶ N)
    (U : X.Opens) (hUd : Dense (U : Set X)) [IsIso (ν ∣_ U)] (hUp : Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N))
    (hc : IsNowhereDense (c.support : Set X)) (hb : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong b c) (h₂ : IsNormalizedBlowup π₂ (c.comap ν))
    (ν' : W₂ ⟶ X') (hν : ν' ≫ b = π₂ ≫ ν) :
    ∃ U' : X'.Opens, Dense (U' : Set X') ∧ IsIso (ν' ∣_ U') ∧ Dense ((ν' ⁻¹ᵁ U' : W₂.Opens) : Set W₂) := by
  have hcN : IsNowhereDense (((c.comap ν).support : Set N)) := by
    rw [Scheme.IdealSheafData.support_comap]
    exact NormalizedTower.isNowhereDense_preimage_of_isIso_restrict ν U hUp c.support.isClosed hc
  obtain ⟨V₂, hV₂iso, hV₂d, hV₂pre, -⟩ :=
    exists_dense_isIso_open_of_isNormalizedBlowup h₂ (dense_compl_support_of_isNowhereDense _ hcN)
  set S : X.Opens := c.support.compl with hS
  have hSd : Dense (S : Set X) := dense_compl_support_of_isNowhereDense c hc
  have hbS : IsIso (b ∣_ S) := Desingularization.Blowup.blowupIsIsoOffCenter X X' b c hb
  have hbSd : Dense ((b ⁻¹ᵁ S : X'.Opens) : Set X') := by
    have h := dense_compl_support_of_isEffectiveCartier hb.1
    rw [Scheme.IdealSheafData.support_comap] at h
    exact h
  set P : Set N := (V₂ : Set N) ∩ (ν ⁻¹ᵁ U : Set N) with hP
  have hPU : P ⊆ (ν ⁻¹ᵁ U : Set N) := Set.inter_subset_right
  have hPo : IsOpen P := V₂.isOpen.inter (ν ⁻¹ᵁ U).isOpen
  have hPd : Dense P := hV₂d.inter_of_isOpen_left hUp V₂.isOpen
  set O : X.Opens := ⟨ν '' P, isOpen_image_of_isIso_restrict ν U hPo hPU⟩ with hO
  have hOd : Dense (O : Set X) := dense_image_of_isIso_restrict ν U hUd hPd
  set U₀ : X.Opens := O ⊓ S with hU₀
  have hU₀d : Dense (U₀ : Set X) := hOd.inter_of_isOpen_left hSd O.isOpen
  have hU₀U : U₀ ≤ U := by
    rintro x ⟨⟨n, hn, rfl⟩, -⟩
    exact hn.2
  have hU₀S : U₀ ≤ S := inf_le_right
  have hU₀V : ν ⁻¹ᵁ U₀ ≤ V₂ := by
    intro n hn
    obtain ⟨⟨m, hm, hmn⟩, -⟩ := hn
    have hpre := preimage_image_of_isIso_restrict ν U hPU
    have : n ∈ ⇑ν ⁻¹' (⇑ν '' P) := ⟨m, hm, hmn⟩
    rw [hpre] at this
    exact this.1
  refine ⟨b ⁻¹ᵁ U₀, ?_, ?_, ?_⟩
  · exact dense_preimage_of_isIso_restrict b S hbSd hU₀d
  · haveI : IsIso (b ∣_ U₀) := isIso_restrict_of_le b S hU₀S
    haveI : IsIso (ν ∣_ U₀) := isIso_restrict_of_le ν U hU₀U
    haveI : IsIso (π₂ ∣_ V₂) := hV₂iso
    haveI : IsIso (π₂ ∣_ ν ⁻¹ᵁ U₀) := isIso_restrict_of_le π₂ V₂ hU₀V
    have h1 : IsIso ((π₂ ≫ ν) ∣_ U₀) := by
      rw [morphismRestrict_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ (π₂ ∣_ ν ⁻¹ᵁ U₀) (ν ∣_ U₀) (isIso_restrict_of_le π₂ V₂ hU₀V) (isIso_restrict_of_le ν U hU₀U)
    have h2 : IsIso ((ν' ≫ b) ∣_ U₀) := by rw [hν]; exact h1
    rw [morphismRestrict_comp] at h2
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν' ∣_ b ⁻¹ᵁ U₀) (b ∣_ U₀) (isIso_restrict_of_le b S hU₀S) h2
  · have e : ν' ⁻¹ᵁ b ⁻¹ᵁ U₀ = π₂ ⁻¹ᵁ ν ⁻¹ᵁ U₀ := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hν]
    rw [e]
    haveI : IsIso (π₂ ∣_ V₂) := hV₂iso
    exact dense_preimage_of_isIso_restrict π₂ V₂ hV₂pre (dense_preimage_of_isIso_restrict ν U hUp hU₀d)

end Desingularization.FunctorialResolution.OfNormalization

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.Ingredients

theorem normalizedBlowup_of_normalization : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupOfNormalization.{u} := by
  intro X X' N W₂ _ _ ν c b π₂ hν hc hb h₂
  obtain ⟨hνfin, -, U, hUd, hUiso, hUp⟩ := hν
  have hcart : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (c.comap (π₂ ≫ ν)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Composition.isEffectiveCartier_comap_of_isNormalizedBlowup h₂
  obtain ⟨ν', hν'⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_lift hb (π₂ ≫ ν) hcart
  have hW : IsNormalScheme W₂ := by
    obtain ⟨_, _, _, _, _, _, hW, _⟩ := h₂
    exact hW
  refine ⟨ν', hν', ?_, hW, ?_⟩
  · haveI := hνfin
    exact OfNormalization.isFinite_lift ν c b π₂ hb h₂ ν' hν'
  · haveI := hUiso
    exact OfNormalization.dense_preimage_lift ν c b π₂ U hUd hUp hc hb h₂ ν' hν'

end Desingularization.FunctorialResolution
