import LargeCharacteristic.Mixed.LogGerm.ConeDc
import LargeCharacteristic.LocalInvariant.ImprovementSteps
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logDropBridgeDim_le_zero {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Surjective g) (I : Ideal R) (hI : I ≤ RingHom.ker g)
    (hm : maximalIdeal R ≤ I.radical) : ringKrullDim S ≤ 0 := by
  have : Ring.KrullDimLE 0 S := Ring.krullDimLE_zero_iff.mpr fun P hP => by
    have hc : (P.comap g).IsPrime := Ideal.comap_isPrime g P
    have hle : maximalIdeal R ≤ P.comap g :=
      hm.trans ((Ideal.radical_mono (hI.trans (Ideal.ker_le_comap g))).trans hc.radical.le)
    have heq : P.comap g = maximalIdeal R := le_antisymm (le_maximalIdeal hc.ne_top) hle
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective g hg (maximalIdeal.isMaximal R) with h | h
    · rw [← heq, Ideal.map_comap_of_surjective g hg] at h
      exact absurd h hP.ne_top
    · rwa [← heq, Ideal.map_comap_of_surjective g hg] at h
  have h0 := Ring.krullDimLE_iff.mp this
  exact_mod_cast h0

private theorem logDropBridgeDim_jacobson {R : Type*} [CommRing R] [IsLocalRing R] :
    maximalIdeal R ≤ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot]
  exact IsLocalRing.maximalIdeal_le_jacobson ⊥

private theorem logDropBridgeDim_encard {ι β : Type*} [Fintype ι] (y : ι → β) :
    (Set.range y).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  simp

private theorem logDropBridgeDim_arith {X : WithBot ℕ∞} {n s : ℕ}
    (h1 : ((n + s : ℕ) : WithBot ℕ∞) ≤ X + (s : WithBot ℕ∞)) (h2 : X ≤ (n : WithBot ℕ∞)) :
    X + (s : WithBot ℕ∞) = ((n + s : ℕ) : WithBot ℕ∞) := by
  induction X using WithBot.recBotCoe with
  | bot => simp at h1
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := h2
      rw [WithBot.coe_le_coe, top_le_iff] at h3
      exact ENat.natCast_ne_top n h3
    | coe k =>
      have h1' : n + s ≤ k + s := by exact_mod_cast h1
      have h2' : k ≤ n := by exact_mod_cast h2
      have : k = n := by omega
      subst this
      norm_cast

section DropBridgeDim

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ N₀ : ℕ} {u : Fin f → D}

set_option maxHeartbeats 1000000 in

theorem logDropBridgeDim_eq (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸
        Ideal.span (Set.range fun j => algebraMap (logGrRed x Y e N nY nE)
          (coneCompletion (logGrRedGrading x Y e N nY nE)) (logGrRedE x Y e N nY nE j))) +
      (s : WithBot ℕ∞) = ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  obtain ⟨hPprime, κ', _, ⟨α⟩⟩ := logConeBase_equiv hS
  have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ := hPprime.ne_top
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hPtop
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have : IsDomain (logConeBase x Y e N nY nE) := by
    have : IsDomain (MvPowerSeries (Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ') :=
      NoZeroDivisors.to_isDomain _
    exact Function.Injective.isDomain α.toRingHom α.injective
  have : IsDomain (MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    NoZeroDivisors.to_isDomain _
  obtain ⟨hcd, -⟩ := logGrRed_isConeCompletionData hS
  obtain ⟨hloc, hnoeth, -, ψ, hψ, hfin, htf⟩ :=
    coneCompletion_structure (logGrRedGrading x Y e N nY nE) hcd
  obtain ⟨hres, hmax, hposdeg, -, -⟩ :=
    coneCompletion_baseChange (logGrRedGrading x Y e N nY nE) hcd ψ hψ hfin
  let ι : logConeBase x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE) :=
    (algebraMap (logGrRed x Y e N nY nE) _).comp
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    have h := congrArg (fun q => q (MvPolynomial.C c)) hψ
    simpa [MvPolynomial.coe_C, ι] using h
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = algebraMap (logGrRed x Y e N nY nE) _
      (logGrRedConeMap x Y e N nY nE (MvPolynomial.X v)) := fun v => by
    have h := congrArg (fun q => q (MvPolynomial.X v)) hψ
    simpa [MvPolynomial.coe_X] using h
  have hbij := coneDcResidue_bijective α ι hres hmax
  let β : κ' ≃+* ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    RingEquiv.ofBijective _ hbij
  have hβ : ∀ k, β k = residue _ (ψ (MvPowerSeries.C (α.symm (MvPowerSeries.C k)))) := fun k => by
    rw [hψC]; rfl
  have hXm : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal _ := fun v => by
    rw [hψX]; exact hposdeg _ _ (hcd.deg_pos v) (hcd.map_X v)
  have hCm : ∀ c ∈ maximalIdeal (logConeBase x Y e N nY nE), ψ (MvPowerSeries.C c) ∈ maximalIdeal _ :=
    fun c hc => by rw [hψC]; exact (hmax c).2 hc
  obtain ⟨hproj, -, hpideal⟩ := coneDc_isProjection α β ψ hβ hXm hCm hfin htf

  have hdimR : ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE)) =
      ((a + f + s : ℕ) : WithBot ℕ∞) := by
    rw [LocalInvariant.admissibleParameters_ringKrullDim hproj]
    have hcard : Fintype.card (Fin (Fintype.card (LogConeVar a nE ⊕
        Fin (f + (Finset.univ.filter fun j => nE j = 0).card)))) = a + f + s := by
      have h1 : (Finset.univ.filter fun j : Fin s => nE j = 0) =
          Finset.univ.filter fun j => ¬ 0 < nE j :=
        Finset.filter_congr fun j _ => by omega
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin s))) (fun j => 0 < nE j)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_subtype, h1]
      omega
    rw [hcard]

  let ιD : D →+* coneCompletion (logGrRedGrading x Y e N nY nE) := ι.comp (Ideal.Quotient.mk _)
  let eb : Fin s → coneCompletion (logGrRedGrading x Y e N nY nE) := fun j =>
    algebraMap (logGrRed x Y e N nY nE) _ (logGrRedE x Y e N nY nE j)
  have hker := logConeKer_eq hS
  have hιker : ∀ d, d ∈ logConeKer x Y e N nY nE → ιD d = 0 := fun d hd => by
    have h0 : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hd
    show ι (Ideal.Quotient.mk _ d) = 0
    rw [h0, map_zero]
  have hx : ∀ i, ιD (x i) = 0 := fun i => hιker _ (by
    rw [hker]; exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hY : ∀ j, ιD (Y j) = 0 := fun j => hιker _ (by
    rw [hker]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hEpos : ∀ j, 0 < nE j → ιD (e j) = 0 := fun j hj => hιker _ (by
    rw [hker]; exact Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩))
  have hE0 : ∀ j, nE j = 0 → ιD (e j) = eb j := fun j h0 => by
    have hv : logVertexE x Y e N nY nE j = algebraMap D _ (e j) := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap]
      show Laurent.monomial (fun _ => -((nE j : ℕ) : ℤ)) (e j) = algebraMap D (Laurent D 1) (e j)
      rw [h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      congr 1
    show algebraMap (logGrRed x Y e N nY nE) _ (logGrRedMk x Y e N nY nE
      (RingHom.kerLift (algebraMap D (logGr x Y e N nY nE)) (Ideal.Quotient.mk _ (e j)))) =
        algebraMap (logGrRed x Y e N nY nE) _ (logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)))
    rw [RingHom.kerLift_mk, hv, Ideal.Quotient.mk_algebraMap]
  have hψXe : ∀ j : {j : Fin s // 0 < nE j}, ψ (MvPowerSeries.X (Sum.inr j)) = eb j.1 := fun j => by
    rw [hψX]
    exact congrArg (algebraMap (logGrRed x Y e N nY nE) _) (MvPolynomial.aeval_X _ _)
  have hmD : (maximalIdeal D).map (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))) =
      maximalIdeal (logConeBase x Y e N nY nE) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hιDm : ∀ d ∈ maximalIdeal D, ιD d ∈ maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    fun d hd => by
      have h1 : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d ∈
          maximalIdeal (logConeBase x Y e N nY nE) := hmD ▸ Ideal.mem_map_of_mem _ hd
      exact (hmax _).2 h1
  have hgen : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e, z ∈ maximalIdeal D :=
    fun z hz => by rw [← hS.preLift.1]; exact Ideal.subset_span hz

  let tt : Fin a ⊕ Fin f → coneCompletion (logGrRedGrading x Y e N nY nE)
    | Sum.inl j => ψ (MvPowerSeries.X (Sum.inl j))
    | Sum.inr k => ιD (u k)
  let E := Ideal.span (Set.range eb)
  have hEm : E ≤ maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    show Ideal.span (Set.range eb) ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe]
    by_cases hj : 0 < nE j
    · have h2 : eb j = ψ (MvPowerSeries.X (Sum.inr ⟨j, hj⟩)) := (hψXe ⟨j, hj⟩).symm
      rw [h2]
      exact hXm _
    · have h2 : eb j = ιD (e j) := (hE0 j (by omega)).symm
      rw [h2]
      exact hιDm _ (hgen _ (Or.inr ⟨j, rfl⟩))
  have hTm : ∀ i, tt i ∈ maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) := by
    rintro (j | k)
    · exact hXm _
    · exact hιDm _ (hgen _ (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hmapA : (maximalIdeal (logConeBase x Y e N nY nE)).map (ψ.comp MvPowerSeries.C) ≤
      E ⊔ Ideal.span (Set.range tt) := by
    rw [← hmD, Ideal.map_map, ← hS.preLift.1, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ((ψ.comp MvPowerSeries.C).comp (Ideal.Quotient.mk _)) z = ιD z := by
      show ψ (MvPowerSeries.C (Ideal.Quotient.mk _ z)) = ι (Ideal.Quotient.mk _ z)
      rw [hψC]
    rw [SetLike.mem_coe, hz']
    rcases hz with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩
    · rw [hx]; exact zero_mem _
    · rw [hY]; exact zero_mem _
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨Sum.inr k, rfl⟩)
    · by_cases hj : 0 < nE j
      · rw [hEpos j hj]; exact zero_mem _
      · rw [hE0 j (by omega)]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
  have hPle : projectionIdeal _ (ψ.comp (coneDcEquiv (LogConeVar a nE) α β).symm.toRingHom) ≤
      E ⊔ Ideal.span (Set.range tt) := by
    rw [hpideal]
    refine sup_le ?_ hmapA
    rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rcases v with j | j
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨Sum.inl j, rfl⟩)
    · show ψ (MvPowerSeries.X (Sum.inr j)) ∈ E ⊔ Ideal.span (Set.range tt)
      rw [hψXe j]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j.1, rfl⟩)
  have hmrad : maximalIdeal (coneCompletion (logGrRedGrading x Y e N nY nE)) ≤
      (E ⊔ Ideal.span (Set.range tt)).radical :=
    (LocalInvariant.improvement_maximalIdeal_le_radical hproj).trans (Ideal.radical_mono hPle)

  have hEne : E ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hEm
  have : Nontrivial (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) :=
    Ideal.Quotient.nontrivial_iff.mpr hEne
  have hQloc : IsLocalRing (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hmQ := map_maximalIdeal_of_surjective (Ideal.Quotient.mk E) Ideal.Quotient.mk_surjective
  let t' := fun i => Ideal.Quotient.mk E (tt i)
  have ht'j : Set.range t' ⊆ Ring.jacobson (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) := by
    rintro _ ⟨i, rfl⟩
    refine logDropBridgeDim_jacobson ?_
    rw [← hmQ]
    exact Ideal.mem_map_of_mem _ (hTm i)
  have hQ1 := ringKrullDim_le_ringKrullDim_quotient_add_encard (Set.range t') ht'j
  have hQ0 : ringKrullDim ((coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) ⧸
      Ideal.span (Set.range t')) ≤ 0 := by
    refine logDropBridgeDim_le_zero ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk E))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      (E ⊔ Ideal.span (Set.range tt)) ?_ hmrad
    refine sup_le (fun z hz => ?_) ?_
    · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hz, map_zero]
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, rfl⟩
  have hQ2 : (Set.range t').encard ≤ ((a + f : ℕ) : ℕ∞) := by
    refine (logDropBridgeDim_encard t').trans ?_
    simp
  have hQ : ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) ≤
      ((a + f : ℕ) : WithBot ℕ∞) := by
    have h3 := add_le_add hQ0 (WithBot.coe_le_coe.2 hQ2)
    refine hQ1.trans (h3.trans_eq ?_)
    rw [zero_add]
    norm_cast

  have hR1 := ringKrullDim_le_ringKrullDim_quotient_add_encard (Set.range eb)
    (fun z hz => logDropBridgeDim_jacobson (hEm (Ideal.subset_span hz)))
  have hR2 : (Set.range eb).encard ≤ (s : ℕ∞) := (logDropBridgeDim_encard eb).trans (by simp)
  have hR : ((a + f + s : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE) ⧸ E) + (s : WithBot ℕ∞) := by
    rw [← hdimR]
    refine hR1.trans (add_le_add le_rfl ?_)
    exact_mod_cast hR2
  rw [hdimR]
  exact logDropBridgeDim_arith hR hQ

end DropBridgeDim

end LargeCharacteristic.Mixed

end
