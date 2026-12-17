import LargeCharacteristic.Mixed.LogGerm.ConeDc
import LargeCharacteristic.Mixed.LogGerm.DropStratum

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeConeMap

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ N₀ : ℕ} {u : Fin f → D}

variable (x Y e N nY nE) in

def dropBridgeConeMap_base :
    logVertexAlgebra x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE) :=
  ((algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))).comp
    (logGrRedMk x Y e N nY nE)).comp (Ideal.Quotient.mk _)

theorem dropBridgeConeMap_base_apply (z : logVertexAlgebra x Y e N nY nE) :
    dropBridgeConeMap_base x Y e N nY nE z =
      algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z)) := rfl

private theorem dropBridgeConeMap_pos_mem [IsNoetherianRing (logGrRed x Y e N nY nE)]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] {k : ℕ} (hk : 0 < k)
    {h : logGrRed x Y e N nY nE} (hh : h ∈ logGrRedGrading x Y e N nY nE k) :
    algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE)) h ∈
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  have hirr : h ∈ (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal := by
    rw [coneCompletion_mem_irrelevant_iff,
      DirectSum.decompose_of_mem_ne (logGrRedGrading x Y e N nY nE) hh hk.ne']
  have := coneCompletion_le_jacobson (Ideal.mem_map_of_mem _ hirr)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this

private theorem dropBridgeConeMap_const_mem (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] {c : D}
    (hc : c ∈ maximalIdeal D) :
    dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ c) ∈
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have := coneCompletion_isNoetherianRing_of_data hdata
  have hker : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≤ maximalIdeal D :=
    IsLocalRing.le_maximalIdeal (logConeBase_equiv hS).1.ne_top
  set c' : logConeBase x Y e N nY nE := Ideal.Quotient.mk _ c
  have heq : dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ c) =
      algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))
        (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c') := rfl
  rw [heq, mem_maximalIdeal, mem_nonunits_iff]
  have h0 : coneComponent (logGrRedGrading x Y e N nY nE) 0
      (algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))
        (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c')) =
      algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE) c' := by
    rw [coneComponent_algebraMap, DirectSum.decompose_of_mem_same _
      (SetLike.algebraMap_mem_graded (logGrRedGrading x Y e N nY nE) c')]
  rw [coneCompletion_isUnit_iff hdata.zero_eq hdata.injective h0]
  intro hu
  obtain ⟨d, hd⟩ := hu.exists_right_inv
  obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hd
  have h1 : (1 : D) ∈ maximalIdeal D := by
    have := sub_mem (Ideal.mul_mem_right d' _ hc) (hker hd)
    simp at this
  exact (maximalIdeal.isMaximal D).ne_top ((Ideal.eq_top_iff_one _).2 h1)

private theorem dropBridgeConeMap_maxL {B : Type*} [CommRing B] (P : Ideal B) [P.IsPrime] :
    maximalIdeal (Localization.AtPrime P) = P.map (algebraMap B (Localization.AtPrime P)) :=
  Localization.AtPrime.map_eq_maximalIdeal.symm

theorem dropBridgeConeMap_comap (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    (maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE))).comap
      (dropBridgeConeMap_base x Y e N nY nE) = logVertexIdeal x Y e N nY nE := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  have hx : ∀ i, x i ∈ maximalIdeal D := fun i => by
    rw [← hS.preLift.1]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ j, Y j ∈ maximalIdeal D := fun j => by
    rw [← hS.preLift.1]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have he : ∀ j, e j ∈ maximalIdeal D := hS.germ.mem_maximalIdeal
  have hmax := logVertexIdeal_isMaximal x Y e N nY nE hx hY he
  have hle : logVertexIdeal x Y e N nY nE ≤
      (maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE))).comap
        (dropBridgeConeMap_base x Y e N nY nE) := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      exact dropBridgeConeMap_const_mem hS hc
    · rw [Ideal.span_le]
      intro g hg
      rw [SetLike.mem_coe, Ideal.mem_comap]
      rcases hg with (((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
            (logVertexT x Y e N nY nE) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
        rw [dropBridgeConeMap_base_apply, hT, map_zero, map_zero]
        exact zero_mem _
      · exact dropBridgeConeMap_pos_mem hS.N_pos
          (Submodule.subset_span ⟨x i, logVertexX x Y e N nY nE i, rfl, rfl⟩)
      · exact dropBridgeConeMap_pos_mem (hS.nY_pos j)
          (Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, rfl⟩)
      · rcases Nat.eq_zero_or_pos (nE j) with h0 | hpos
        · have hEq : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
            apply Subtype.ext
            simp [logVertexE, h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap]
            rfl
          rw [hEq]
          exact dropBridgeConeMap_const_mem hS (he j)
        · exact dropBridgeConeMap_pos_mem hpos
            (Submodule.subset_span ⟨e j, logVertexE x Y e N nY nE j, rfl, rfl⟩)
  exact (hmax.eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top) hle).symm

theorem dropBridgeConeMap_exists_lift (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    ∃ π : logDropRing x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE),
      ∀ z, π (logDropMk x Y e N nY nE z) = dropBridgeConeMap_base x Y e N nY nE z := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hS.germ.isAdicComplete
  have hP : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hP.ne_top
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hP.ne_top
  have hC := coneCompletion_isAdicComplete hdata
  obtain ⟨F, hF⟩ := dropStratum_completion_lift hC (logVertexIdeal x Y e N nY nE)
    (dropBridgeConeMap_base x Y e N nY nE) (dropBridgeConeMap_comap hS)
  exact ⟨F, hF⟩

private theorem dropBridgeConeMap_const_approx (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (c : coneCompletion (logGrRedGrading x Y e N nY nE)) :
    ∃ d : D, c - dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ d) ∈
      (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal.map
        (algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))) := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  obtain ⟨a0, ha0⟩ := hdata.zero_eq _ (coneComponent_mem 0 c)
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective a0
  refine ⟨d, coneCompletion_mem_map_of_zero ?_⟩
  have hd : dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ d) =
      algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))
        (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE)
          (Ideal.Quotient.mk _ d)) := rfl
  rw [coneComponent_sub, ← ha0, hd, coneComponent_algebraMap,
    DirectSum.decompose_of_mem_same _ (SetLike.algebraMap_mem_graded _ _), sub_self]

private theorem dropBridgeConeMap_irr_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal.map
        (algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))) ≤
      (logVertexIdeal x Y e N nY nE).map (dropBridgeConeMap_base x Y e N nY nE) := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  have hcomap := dropBridgeConeMap_comap hS
  rw [Ideal.map_le_iff_le_comap]
  intro z hz
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective g
  have hw : dropBridgeConeMap_base x Y e N nY nE w ∈
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    have := coneCompletion_le_jacobson (Ideal.mem_map_of_mem
      (algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))) hz)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have hwV : w ∈ logVertexIdeal x Y e N nY nE := by
    rw [← hcomap]
    exact hw
  exact Ideal.mem_map_of_mem _ hwV

theorem dropBridgeConeMap_map_vertex (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))] :
    (logVertexIdeal x Y e N nY nE).map (dropBridgeConeMap_base x Y e N nY nE) =
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  have hcomap := dropBridgeConeMap_comap hS
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 hcomap.ge
  · intro y hy
    obtain ⟨d, hd⟩ := dropBridgeConeMap_const_approx hS y
    have hdm : dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ d) ∈
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
      have h1 := coneCompletion_le_jacobson hd
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h1
      have h2 := sub_mem hy h1
      rwa [sub_sub_cancel] at h2
    have hdV : algebraMap D _ d ∈ logVertexIdeal x Y e N nY nE := by
      rw [← hcomap]
      exact hdm
    rw [← sub_add_cancel y (dropBridgeConeMap_base x Y e N nY nE (algebraMap D _ d))]
    exact add_mem (dropBridgeConeMap_irr_le hS hd) (Ideal.mem_map_of_mem _ hdV)

theorem dropBridgeConeMap_surjective (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (π : logDropRing x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE))
    (hπ : ∀ z, π (logDropMk x Y e N nY nE z) = dropBridgeConeMap_base x Y e N nY nE z) :
    Function.Surjective π := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hS.germ.isAdicComplete
  have hP : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := (logConeBase_equiv hS).1
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hP.ne_top
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hP.ne_top
  have hC := coneCompletion_isAdicComplete hdata
  have hcomp : (π.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (logDropRing x Y e N nY nE))).comp (algebraMap (logVertexAlgebra x Y e N nY nE)
        (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) =
      dropBridgeConeMap_base x Y e N nY nE :=
    RingHom.ext fun z => hπ z
  have : IsAdicComplete ((maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE))).map
      (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logDropRing x Y e N nY nE))) (logDropRing x Y e N nY nE) :=
    AdicCompletion.isAdicComplete_self _ (Ideal.fg_of_isNoetherianRing _)
  have key : ∀ K : Ideal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)),
      K = (logVertexIdeal x Y e N nY nE).map (algebraMap _ _) →
      K.map (π.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logDropRing x Y e N nY nE))) =
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rintro K rfl
    rw [Ideal.map_map, hcomp, dropBridgeConeMap_map_vertex hS]
  have hI : ((maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE))).map
      (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logDropRing x Y e N nY nE))).map π =
      maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rw [Ideal.map_map]
    exact key _ (dropBridgeConeMap_maxL (logVertexIdeal x Y e N nY nE))
  have : IsHausdorff (((maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE))).map
      (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE))
        (logDropRing x Y e N nY nE))).map π) (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rw [hI]
    infer_instance
  have hsurj : Function.Surjective ((Ideal.Quotient.mk
      (maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)))).comp π) := by
    intro q
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    have happ := dropBridgeConeMap_const_approx (p₀ := p₀) (N₀ := N₀) (u := u) hS c
    obtain ⟨d, hd⟩ := happ
    refine ⟨logDropMk x Y e N nY nE (algebraMap D _ d), ?_⟩
    rw [RingHom.comp_apply, hπ, Ideal.Quotient.eq, ← neg_sub]
    refine neg_mem ?_
    rw [← dropBridgeConeMap_map_vertex hS]
    exact dropBridgeConeMap_irr_le hS hd
  refine surjective_of_mk_map_comp_surjective (I := (maximalIdeal (Localization.AtPrime
    (logVertexIdeal x Y e N nY nE))).map (algebraMap (Localization.AtPrime
      (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE))) π ?_
  rw [hI]
  exact hsurj

private theorem dropBridgeConeMap_evalₐ_factor {L : Type*} [CommRing L] (I : Ideal L) {k n : ℕ}
    (hle : k ≤ n) (r : AdicCompletion I L) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n r) = AdicCompletion.evalₐ I k r := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I L r
  simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq]
  have hc := c.property hle
  rw [SModEq.sub_mem] at hc
  have h' : c.val k - c.val n ∈ I ^ k := by simpa [smul_eq_mul, Ideal.mul_top] using hc
  have h'' := neg_mem h'
  rwa [neg_sub] at h''

private theorem dropBridgeConeMap_adicLift {L S : Type*} [CommRing L] [CommRing S] (I : Ideal L)
    (J : Ideal S) [IsAdicComplete J S] (g : L →+* S) (hg : I ≤ J.comap g) :
    ∃ G : AdicCompletion I L →+* S, G.comp (algebraMap L (AdicCompletion I L)) = g := by
  have hn : ∀ n : ℕ, I ^ n ≤ (J ^ n).comap g := fun n =>
    (Ideal.pow_right_mono hg n).trans (Ideal.le_comap_pow g n)
  let F : (n : ℕ) → AdicCompletion I L →+* S ⧸ J ^ n := fun n =>
    (Ideal.quotientMap (J ^ n) g (hn n)).comp
      (AdicCompletion.evalₐ I n : AdicCompletion I L →+* L ⧸ I ^ n)
  have hF : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow J hle).comp (F n) = F k := by
    intro k n hle
    ext r
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n r)
    have hk : AdicCompletion.evalₐ I k r = Ideal.Quotient.mk (I ^ k) y := by
      rw [← dropBridgeConeMap_evalₐ_factor I hle r, ← hy]
      simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
    simp only [F, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, hk, ← hy,
      Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  refine ⟨IsAdicComplete.liftRingHom J F hF, ?_⟩
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n l
  simp only [RingHom.coe_comp, Function.comp_apply, IsAdicComplete.mk_liftRingHom]
  simp [F, AdicCompletion.algebraMap_apply]

private theorem dropBridgeConeMap_ext {L S : Type*} [CommRing L] [CommRing S] (I : Ideal L)
    (hI : I.FG) (J : Ideal S) (hJ : IsHausdorff J S) (φ ψ : AdicCompletion I L →+* S)
    (h : ∀ l, φ (algebraMap L _ l) = ψ (algebraMap L _ l))
    (hφ : ∀ a ∈ I, φ (algebraMap L _ a) ∈ J) (hψ : ∀ a ∈ I, ψ (algebraMap L _ a) ∈ J) :
    φ = ψ := by
  have := hJ
  ext r
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := J)
  intro n
  have key : ∀ χ : AdicCompletion I L →+* S, (∀ a ∈ I, χ (algebraMap L _ a) ∈ J) →
      ∀ y ∈ (I ^ n • ⊤ : Submodule L (AdicCompletion I L)), χ y ∈ J ^ n := by
    intro χ hχ y hy
    have hpow : I ^ n ≤ (J ^ n).comap (χ.comp (algebraMap L _)) :=
      (Ideal.pow_right_mono (fun a ha => hχ a ha) n).trans (Ideal.le_comap_pow _ n)
    refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun z w hz hw => ?_)
    · rw [Algebra.smul_def, map_mul]
      exact Ideal.mul_mem_right _ _ (hpow ha)
    · rw [map_add]
      exact add_mem hz hw
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I L r
  set l := c.val n
  have hmem : AdicCompletion.mk I L c - algebraMap L _ l ∈
      (I ^ n • ⊤ : Submodule L (AdicCompletion I L)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub]
    simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_eq_zero.2 rfl
  have h1 := key φ hφ _ hmem
  have h2 := key ψ hψ _ hmem
  rw [map_sub, h l] at h1
  rw [map_sub] at h2
  have h3 := sub_mem h1 h2
  rw [sub_sub_sub_cancel_right] at h3
  rw [SModEq.sub_mem, sub_zero]
  simpa [smul_eq_mul, Ideal.mul_top] using h3

private theorem dropBridgeConeMap_quot_mem {R : Type*} [CommRing R] [IsLocalRing R] (K : Ideal R)
    [IsLocalRing (R ⧸ K)] (hK : K ≠ ⊤) {r : R} (hr : r ∈ maximalIdeal R) :
    Ideal.Quotient.mk K r ∈ maximalIdeal (R ⧸ K) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨d, hd⟩ := hu.exists_right_inv
  obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [← map_mul, ← map_one (Ideal.Quotient.mk K), Ideal.Quotient.eq] at hd
  have h1 := sub_mem (Ideal.mul_mem_right d' _ hr) (IsLocalRing.le_maximalIdeal hK hd)
  rw [sub_sub_cancel] at h1
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)

set_option maxHeartbeats 1000000 in

theorem dropBridgeConeMap_ker_le (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    [IsNoetherianRing (logDropRing x Y e N nY nE)]
    (hR : IsAdicComplete (maximalIdeal (logDropRing x Y e N nY nE)) (logDropRing x Y e N nY nE))
    (π : logDropRing x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE))
    (hπ : ∀ z, π (logDropMk x Y e N nY nE z) = dropBridgeConeMap_base x Y e N nY nE z) :
    RingHom.ker π ≤
      (Ideal.span {logDropMk x Y e N nY nE (logVertexT x Y e N nY nE)}).radical := by
  obtain ⟨hdata, -⟩ := logGrRed_isConeCompletionData hS
  have := hS.germ.isNoetherianRing
  have : IsNoetherianRing (logGrRed x Y e N nY nE) := coneCompletion_isNoetherianRing_of_data hdata
  have := hR
  have hcomap := dropBridgeConeMap_comap hS
  set t := logDropMk x Y e N nY nE (logVertexT x Y e N nY nE)
  set K := (Ideal.span {t}).radical with hKdef
  have hV : ∀ v ∈ logVertexIdeal x Y e N nY nE,
      logDropMk x Y e N nY nE v ∈ maximalIdeal (logDropRing x Y e N nY nE) := by
    intro v hv
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := hu.map π
    rw [hπ] at h1
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (Ideal.mem_comap.1 (hcomap.ge hv)))) h1
  have ht : t ∈ maximalIdeal (logDropRing x Y e N nY nE) :=
    hV _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))))
  have hKm : K ≤ maximalIdeal (logDropRing x Y e N nY nE) :=
    (maximalIdeal.isMaximal _).isPrime.radical_le_iff.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 ht))
  have hK : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hKm
  have : IsLocalRing (logDropRing x Y e N nY nE ⧸ K) := sepFinite_quotient_isLocalRing K hK
  have hComplete : IsAdicComplete (maximalIdeal (logDropRing x Y e N nY nE ⧸ K))
      (logDropRing x Y e N nY nE ⧸ K) := sepFinite_quotient_isAdicComplete K hK
  have hred : IsReduced (logDropRing x Y e N nY nE ⧸ K) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  set q : logDropRing x Y e N nY nE →+* logDropRing x Y e N nY nE ⧸ K := Ideal.Quotient.mk K
  have hqm : ∀ r ∈ maximalIdeal (logDropRing x Y e N nY nE),
      q r ∈ maximalIdeal (logDropRing x Y e N nY nE ⧸ K) :=
    fun r hr => dropBridgeConeMap_quot_mem K hK hr
  set g : logVertexAlgebra x Y e N nY nE →+* logDropRing x Y e N nY nE ⧸ K :=
    q.comp ((algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE)).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE) (Localization.AtPrime (logVertexIdeal x Y e N nY nE))))
  have hgT : g (logVertexT x Y e N nY nE) = 0 := by
    show q t = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical (Ideal.subset_span rfl))
  let g1 : logGr x Y e N nY nE →+* logDropRing x Y e N nY nE ⧸ K :=
    Ideal.Quotient.lift _ g (fun b hb => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      rw [map_mul, hgT, mul_zero])
  let g2 : logGrRed x Y e N nY nE →+* logDropRing x Y e N nY nE ⧸ K :=
    Ideal.Quotient.lift (nilradical (logGr x Y e N nY nE)) g1 (fun b hb =>
      IsReduced.eq_zero _ ((mem_nilradical.1 hb).map g1))
  have hg2 : ∀ z, g2 (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z)) =
      q (logDropMk x Y e N nY nE z) := fun z => rfl
  have hirr : (HomogeneousIdeal.irrelevant (logGrRedGrading x Y e N nY nE)).toIdeal ≤
      (maximalIdeal (logDropRing x Y e N nY nE ⧸ K)).comap g2 := by
    intro z hz
    obtain ⟨gg, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective gg
    have hw : dropBridgeConeMap_base x Y e N nY nE w ∈
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
      have := coneCompletion_le_jacobson (Ideal.mem_map_of_mem
        (algebraMap _ (coneCompletion (logGrRedGrading x Y e N nY nE))) hz)
      rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
    have hwV : w ∈ logVertexIdeal x Y e N nY nE := by
      rw [← hcomap]
      exact hw
    exact (show g2 (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ w)) ∈
      maximalIdeal (logDropRing x Y e N nY nE ⧸ K) from (hg2 w).symm ▸ hqm _ (hV w hwV))
  obtain ⟨ρ, hρ⟩ := dropBridgeConeMap_adicLift _ (maximalIdeal (logDropRing x Y e N nY nE ⧸ K)) g2
    hirr
  have hρF : ∀ z, ρ (dropBridgeConeMap_base x Y e N nY nE z) = q (logDropMk x Y e N nY nE z) := by
    intro z
    rw [dropBridgeConeMap_base_apply, ← hg2]
    exact congrArg (fun G => G (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z))) hρ
  have hρm : maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ≤
      (maximalIdeal (logDropRing x Y e N nY nE ⧸ K)).comap ρ := by
    rw [← dropBridgeConeMap_map_vertex hS, Ideal.map_le_iff_le_comap]
    intro v hv
    show ρ (dropBridgeConeMap_base x Y e N nY nE v) ∈
      maximalIdeal (logDropRing x Y e N nY nE ⧸ K)
    rw [hρF]
    exact hqm _ (hV v hv)
  have hcomp : (π.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE))).comp
      (algebraMap (logVertexAlgebra x Y e N nY nE) (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) = dropBridgeConeMap_base x Y e N nY nE :=
    RingHom.ext hπ
  have key : ∀ J : Ideal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)), J = (logVertexIdeal x Y e N nY nE).map (algebraMap _ (Localization.AtPrime (logVertexIdeal x Y e N nY nE))) →
      J.map (π.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE))) =
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rintro J rfl
    rw [Ideal.map_map, hcomp, dropBridgeConeMap_map_vertex hS]
  have hL := key _ (dropBridgeConeMap_maxL (logVertexIdeal x Y e N nY nE))
  have hπm : ∀ l ∈ maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)),
      π (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE) l) ∈
        maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    intro l hl
    have hmm := Ideal.mem_map_of_mem (π.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE))) hl
    exact hL.le hmm
  have hHaus : IsHausdorff (maximalIdeal (logDropRing x Y e N nY nE ⧸ K))
      (logDropRing x Y e N nY nE ⧸ K) :=
    hComplete.toIsHausdorff
  have hq : ρ.comp π = q := by
    refine dropBridgeConeMap_ext (L := Localization.AtPrime (logVertexIdeal x Y e N nY nE))
      (S := logDropRing x Y e N nY nE ⧸ K)
      (maximalIdeal (Localization.AtPrime (logVertexIdeal x Y e N nY nE)))
      (Ideal.fg_of_isNoetherianRing _) (maximalIdeal (logDropRing x Y e N nY nE ⧸ K)) hHaus
      (ρ.comp π) q (fun l => ?_)
      (fun l hl => ?_) (fun l hl => ?_)
    · have hloc : ((ρ.comp π).comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE))) =
          q.comp (algebraMap (Localization.AtPrime (logVertexIdeal x Y e N nY nE)) (logDropRing x Y e N nY nE)) := by
        apply IsLocalization.ringHom_ext (logVertexIdeal x Y e N nY nE).primeCompl
        refine RingHom.ext fun z => ?_
        show ρ (π (logDropMk x Y e N nY nE z)) = q (logDropMk x Y e N nY nE z)
        rw [hπ, hρF]
      exact congrArg (fun G => G l) hloc
    · exact hρm (hπm l hl)
    · refine hqm _ ?_
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (hπm l hl))) (hu.map π)
  intro r hr
  rw [RingHom.mem_ker] at hr
  have h1 := congrArg (fun G => G r) hq
  simp only [RingHom.coe_comp, Function.comp_apply, hr, map_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1.symm

theorem dropBridgeConeMap_exists (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE))]
    (hRn : IsNoetherianRing (logDropRing x Y e N nY nE))
    (hR : IsAdicComplete (maximalIdeal (logDropRing x Y e N nY nE)) (logDropRing x Y e N nY nE)) :
    ∃ π : logDropRing x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE),
      Function.Surjective π ∧
      (∀ z : logVertexAlgebra x Y e N nY nE, π (logDropMk x Y e N nY nE z) =
        algebraMap (logGrRed x Y e N nY nE) (coneCompletion (logGrRedGrading x Y e N nY nE))
          (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z))) ∧
      RingHom.ker π ≤
        (Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0}).radical := by
  have := hRn
  obtain ⟨π, hπ⟩ := dropBridgeConeMap_exists_lift hS
  have h0 : logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0 =
      logDropMk x Y e N nY nE (logVertexT x Y e N nY nE) := by
    simp [logDropFamily, logDropMk]
  refine ⟨π, dropBridgeConeMap_surjective hS π hπ, hπ, ?_⟩
  rw [h0]
  exact dropBridgeConeMap_ker_le hS hR π hπ

end DropBridgeConeMap

end LargeCharacteristic.Mixed

end
