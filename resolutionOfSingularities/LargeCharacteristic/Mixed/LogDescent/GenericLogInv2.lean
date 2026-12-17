import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogDescent.FormalFibreSep
import LargeCharacteristic.Mixed.LogGerm.Special
import LargeCharacteristic.Excellent.FormalFibreDim
import LargeCharacteristic.Descent.CompletionEquiv

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section GenericLogInv2Helpers

variable {d p₀ : ℕ} (gau : Gauge (d + 2))

private theorem logGenInv2_lex_fst {α β : Type*} [PartialOrder α] [Preorder β] {x y : Lex (α × β)}
    (h : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 := by
  rcases Prod.Lex.le_iff.1 h with h | h
  · exact h.le
  · exact h.1.le

private theorem logGenInv2_lex_snd {α β : Type*} [PartialOrder α] [Preorder β] {x y : Lex (α × β)}
    (h : x ≤ y) (h1 : (ofLex x).1 = (ofLex y).1) : (ofLex x).2 ≤ (ofLex y).2 := by
  rcases Prod.Lex.le_iff.1 h with h | h
  · exact absurd h1 h.ne
  · exact h.2

private theorem logGenInv2_sandwich {μ₁ μ₂ μ₃ : ℕ} {v₁ v₂ v₃ : LogValue}
    (h12 : logIoValue μ₁ v₁ ≤ logIoValue μ₂ v₂) (h23 : logIoValue μ₂ v₂ ≤ logIoValue μ₃ v₃)
    (hμ : μ₃ = μ₁) (hc : (ofLex v₃).1 = (ofLex v₁).1) :
    μ₂ = μ₁ ∧ (ofLex v₂).1 = (ofLex v₁).1 := by
  have hμ2 : μ₂ = μ₁ := by
    have a12 := logGenInv2_lex_fst h12
    have a23 := logGenInv2_lex_fst h23
    simp only [logIoValue, ofLex_toLex, OrderDual.toDual_le_toDual] at a12 a23
    omega
  refine ⟨hμ2, ?_⟩
  have b12 := logGenInv2_lex_snd h12 (by simp [logIoValue, hμ2])
  have b23 := logGenInv2_lex_snd h23 (by simp [logIoValue, hμ2, hμ])
  simp only [logIoValue, ofLex_toLex] at b12 b23
  have c12 := logGenInv2_lex_fst b12
  have c23 := logGenInv2_lex_fst b23
  rw [hc] at c23
  exact le_antisymm c23 c12

private theorem logGenInv2_transport (hreindex : LogOReindexProp.{u} gau p₀)
    (hmap : LogOMapRingEquivProp.{u} gau p₀) {T U : Type u} [CommRing T] [IsLocalRing T]
    [CommRing U] [IsLocalRing U] {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : κ → T) (g : κ' → U)
    (ψ : T ≃+* U) (σ : κ ≃ κ') (h : ∀ k, ψ (f k) = g (σ k)) (hT : LogLocal p₀ d T f)
    (hU : LogLocal p₀ d U g) :
    logOMu U g = logOMu T f ∧ logOVal gau U g = logOVal gau T f := by
  obtain ⟨h1, h2, -⟩ := hmap T U f ψ hT
  obtain ⟨h3, h4, -⟩ := hreindex U g σ hU
  have hfun : (fun j => ψ (f j)) = g ∘ σ := funext h
  rw [hfun] at h1 h2
  exact ⟨h3.symm.trans h1, h4.symm.trans h2⟩

private theorem logGenInv2_disjoint {R : Type u} [CommRing R] {y y' : Ideal R} [y'.IsPrime]
    (hyy : y ≤ y') : Disjoint (y'.primeCompl : Set R) y := by
  rw [Set.disjoint_left]
  intro a ha hay
  exact ha (hyy hay)

private theorem logGenInv2_map_isPrime {R : Type u} [CommRing R] (y y' : Ideal R) [y.IsPrime]
    [y'.IsPrime] (hyy : y ≤ y') : (y.map (algebraMap R (Localization.AtPrime y'))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint y'.primeCompl _ y inferInstance
    (logGenInv2_disjoint hyy)

private theorem logGenInv2_comap_map {R : Type u} [CommRing R] (y y' : Ideal R) [y.IsPrime]
    [y'.IsPrime] (hyy : y ≤ y') :
    (y.map (algebraMap R (Localization.AtPrime y'))).comap (algebraMap R (Localization.AtPrime y')) =
      y :=
  IsLocalization.under_map_of_isPrime_disjoint (I := y) y'.primeCompl _ inferInstance
    (logGenInv2_disjoint hyy)

private theorem logGenInv2_locLoc {R : Type u} [CommRing R] (y y' : Ideal R) [y.IsPrime]
    [y'.IsPrime] (hyy : y ≤ y') [(y.map (algebraMap R (Localization.AtPrime y'))).IsPrime] :
    ∃ ψ : Localization.AtPrime (y.map (algebraMap R (Localization.AtPrime y'))) ≃+*
        Localization.AtPrime y, ∀ r : R,
      ψ (algebraMap (Localization.AtPrime y') _ (algebraMap R (Localization.AtPrime y') r)) =
        algebraMap R (Localization.AtPrime y) r := by
  have hc := logGenInv2_comap_map y y' hyy
  have h1 : IsLocalization.AtPrime
      (Localization.AtPrime (y.map (algebraMap R (Localization.AtPrime y'))))
      ((y.map (algebraMap R (Localization.AtPrime y'))).comap
        (algebraMap R (Localization.AtPrime y'))) := inferInstance
  have h2 : IsLocalization.AtPrime
      (Localization.AtPrime (y.map (algebraMap R (Localization.AtPrime y')))) y := by
    have hsub : ((y.map (algebraMap R (Localization.AtPrime y'))).comap
        (algebraMap R (Localization.AtPrime y'))).primeCompl = y.primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hc]
    show IsLocalization y.primeCompl _
    rw [← hsub]
    exact h1
  refine ⟨(IsLocalization.algEquiv y.primeCompl
    (Localization.AtPrime (y.map (algebraMap R (Localization.AtPrime y'))))
    (Localization.AtPrime y)).toRingEquiv, fun r => ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact (IsLocalization.algEquiv y.primeCompl _ _).commutes r

private theorem logGenInv2_dim_one {O : Type u} [CommRing O] [IsLocalRing O] (y : Ideal O)
    [y.IsPrime] (hym : y ≠ maximalIdeal O)
    (hsat : ∀ P : Ideal O, P.IsPrime → y ≤ P → P = y ∨ P = maximalIdeal O) :
    ringKrullDim (O ⧸ y) = 1 := by
  have : IsLocalRing (O ⧸ y) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  rw [ringKrullDim_eq_one_iff_of_isLocalRing_isDomain]
  refine ⟨fun hf => hym ?_, fun x hx => ?_⟩
  · have := Ideal.Quotient.maximal_of_isField y hf
    exact IsLocalRing.eq_maximalIdeal inferInstance
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨hJ1, hJ2⟩ => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hP : (J.comap (Ideal.Quotient.mk y)).IsPrime := Ideal.comap_isPrime _ _
    have hyP : y ≤ J.comap (Ideal.Quotient.mk y) := fun b hb => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hb]
      exact J.zero_mem
    have ha : a ∈ J.comap (Ideal.Quotient.mk y) :=
      Ideal.mem_comap.2 (hJ1 (Ideal.mem_span_singleton_self _))
    rcases hsat _ hP hyP with h | h
    · exfalso
      rw [h] at ha
      exact hx (Ideal.Quotient.eq_zero_iff_mem.2 ha)
    · intro b hb
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hc : c ∈ maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
        exact fun hu => hb (hu.map _)
      rw [← h] at hc
      exact hc

section CompletionMap

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (ρ : A →+* B)
  [IsLocalHom ρ]

private theorem logGenInv2_pow_le (n : ℕ) :
    maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (map_nonunit ρ x hx)) n

private def logGenInv2_quot (n : ℕ) : A ⧸ maximalIdeal A ^ n →+* B ⧸ maximalIdeal B ^ n :=
  Ideal.quotientMap (maximalIdeal B ^ n) ρ (logGenInv2_pow_le ρ n)

private theorem logGenInv2_quot_mk (n : ℕ) (a : A) :
    logGenInv2_quot ρ n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ρ a) :=
  Ideal.quotientMap_mk

private theorem logGenInv2_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp
        ((logGenInv2_quot ρ n).comp (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom) =
      (logGenInv2_quot ρ m).comp (AdicCompletion.evalₐ (maximalIdeal A) m).toRingHom := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← CompletionEquiv.factorPow_evalₐ _ hle x]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
  rw [← ha, logGenInv2_quot_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, logGenInv2_quot_mk]

private def logGenInv2_compHom :
    AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B :=
  AdicCompletion.liftRingHom (maximalIdeal B)
    (fun n => (logGenInv2_quot ρ n).comp (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom)
    (logGenInv2_compat ρ)

private theorem logGenInv2_evalₐ_compHom (n : ℕ) (x : AdicCompletion (maximalIdeal A) A) :
    AdicCompletion.evalₐ (maximalIdeal B) n (logGenInv2_compHom ρ x) =
      logGenInv2_quot ρ n (AdicCompletion.evalₐ (maximalIdeal A) n x) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (logGenInv2_compat ρ) n x

private theorem logGenInv2_compHom_comp :
    (logGenInv2_compHom ρ).comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
      (algebraMap B (AdicCompletion (maximalIdeal B) B)).comp ρ := by
  refine RingHom.ext fun a => AdicCompletion.ext_evalₐ fun n => ?_
  simp only [RingHom.comp_apply]
  rw [logGenInv2_evalₐ_compHom, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.evalₐ_of, logGenInv2_quot_mk, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of]

end CompletionMap

private theorem logGenInv2_isLogGerm_comp {D : Type u} [CommRing D] [IsLocalRing D] {s n : ℕ}
    {e : Fin s → D} {p₀ N₀ : ℕ} (h : IsLogGerm D e p₀ N₀) (π : Fin n ≃ Fin s) :
    IsLogGerm D (fun k => e (π k)) p₀ N₀ := by
  have hns : n = s := by simpa using Fintype.card_congr π
  subst hns
  have hr : Set.range (fun k => e (π k)) = Set.range e := π.surjective.range_comp e
  refine ⟨h.isNoetherianRing, h.isAdicComplete, h.isReduced, h.infinite_residueField,
    h.equidimensional, h.prime_residueChar, h.le_residueChar, ?_, fun j => h.mem_maximalIdeal _, ?_⟩
  · rcases h.vertical with h0 | ⟨hs, hj⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hs, fun j => hj _⟩
  · rw [hr]
    exact h.dim_quotient

private theorem logGenInv2_cast {D : Type u} [CommRing D] [IsLocalRing D] {N : ℕ} (g : Gauge N)
    {n m : ℕ} (h : n = m) (f : Fin m → D) :
    logVal D (fun k => f (Fin.cast h k)) g g = logVal D f g g ∧
      logMu D (fun k => f (Fin.cast h k)) = logMu D f := by
  subst h
  simp [Fin.cast_eq_self]
variable (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg in

private theorem logGenInv2_step (hreindex : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O]
    [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) (hO : LogLocal p₀ d O e) (y : Ideal O)
    [y.IsPrime] (hall : ∀ j, e j ∈ y) (hdim : ringKrullDim (O ⧸ y) = 1)
    (hy1 : LogLocal p₀ d (Localization.AtPrime y) (logSub e y))
    (hμ : logOMu (Localization.AtPrime y) (logSub e y) = logOMu O e)
    (hc : (ofLex (logOVal gau (Localization.AtPrime y) (logSub e y))).1 =
      (ofLex (logOVal gau O e)).1) :
    (ofLex (logOVal gau (Localization.AtPrime y) (logSub e y))).2 = (ofLex (logOVal gau O e)).2 := by
  have : IsNoetherianRing O := hO.excellent.1
  have : IsDomain O := hO.isDomain
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  obtain ⟨hD, -⟩ := logLocal_completion_isLogGerm hO
  obtain ⟨hD₁, -⟩ := logLocal_completion_isLogGerm hy1
  have hp : (ringChar (ResidueField O)).Prime := hO.prime_residueChar
  obtain ⟨j₀⟩ := hO.nonempty
  have hpy : ((ringChar (ResidueField O) : ℕ) : O) ∈ y :=
    (Ideal.span_singleton_le_iff_mem y).2 (hall j₀) (hO.residueChar_mem j₀)
  have hle : y.map (algebraMap O (logCompletion O)) ≤ maximalIdeal (logCompletion O) :=
    Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2
      (map_nonunit _ x (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hx))
  obtain ⟨y', hy'min, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hy'p : y'.IsPrime := hy'min.1.1
  have hcomap : y = y'.comap (algebraMap O (logCompletion O)) := by
    have h1 : y ≤ y'.comap (algebraMap O (logCompletion O)) :=
      Ideal.map_le_iff_le_comap.1 hy'min.1.2
    have : y'.LiesOver (y'.comap (algebraMap O (logCompletion O))) := ⟨rfl⟩
    have : (y'.comap (algebraMap O (logCompletion O))).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨P, hPle, hPp, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := y) y' h1
    have hyP : y.map (algebraMap O (logCompletion O)) ≤ P :=
      Ideal.map_le_iff_le_comap.2 (le_of_eq hPl.over)
    have hPy : P = y' := le_antisymm hPle (hy'min.2 ⟨hPp, hyP⟩ hPle)
    rw [hPy] at hPl
    exact hPl.over
  obtain ⟨hflat, hmax, hsep⟩ := logFormalFibreSep_main hO.excellent hp y hpy y' hy'min hcomap
  have : IsNoetherianRing (Localization.AtPrime y') :=
    IsLocalization.isNoetherianRing y'.primeCompl _ inferInstance
  set S := logSupportIn (logOFamily O e) y' with hS
  have hSall : ∀ k, k ∈ S := fun k => by
    simp only [hS, logSupportIn, Finset.mem_filter, Finset.mem_univ, true_and]
    have : e ((Fintype.equivFin ι).symm k) ∈ y'.comap (algebraMap O (logCompletion O)) :=
      hcomap ▸ hall _
    exact this
  let σf : Fin S.card → {j // e j ∈ y} := fun k =>
    ⟨(Fintype.equivFin ι).symm (S.orderEmbOfFin rfl k), hall _⟩
  have hσb : Function.Bijective σf := by
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · have := congrArg Subtype.val hab
      simpa [σf] using this
    · obtain ⟨k, hk⟩ : Fintype.equivFin ι j.1 ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (hSall _)
      exact ⟨k, Subtype.ext (by simp [σf, hk])⟩
  let σ : Fin S.card ≃ {j // e j ∈ y} := Equiv.ofBijective σf hσb
  have hcard : Fintype.card (Fin S.card) = S.card := Fintype.card_fin _
  let σh : Fin S.card ≃ {j // e j ∈ y} :=
    (Fintype.equivFin (Fin S.card)).trans ((finCongr hcard).trans σ)
  let e₁ : Fin (Fintype.card (Fin S.card)) → Localization.AtPrime y := fun m =>
    logSub e y (σ (Fin.cast hcard m))
  have hfam3 : logOFamily (Localization.AtPrime y) (logSub e y ∘ σh) = fun m =>
      algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) (e₁ m) := by
    funext m
    simp [logOFamily, σh, e₁]
  have hfam1 : (fun m => algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))
      (e₁ m)) = fun m => logOFamily (Localization.AtPrime y) (logSub e y)
        (((finCongr hcard).trans (σ.trans (Fintype.equivFin _))) m) := by
    funext m
    simp [logOFamily, e₁]
  have hD₁' : IsLogGerm (logCompletion (Localization.AtPrime y)) (fun m =>
      algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) (e₁ m)) p₀ (d + 2) := by
    rw [hfam1]
    exact logGenInv2_isLogGerm_comp hD₁ _
  set ρ := Localization.localRingHom y y' (algebraMap O (logCompletion O)) hcomap with hρ
  have hfam2 : (fun m => algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
      (ρ (e₁ m))) = fun m => logSubFamily (logOFamily O e) y' (Fin.cast hcard m) := by
    funext m
    simp only [hρ, e₁, σ, σf, Equiv.ofBijective_apply, logSub, Localization.localRingHom_to_map,
      logSubFamily, logOFamily, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    rfl
  have hDy' : IsLogGerm (logCompletion (Localization.AtPrime y')) (logSubFamily (logOFamily O e) y')
      p₀ (d + 2) :=
    logSpecial_isLogGerm hD y' ⟨Fintype.equivFin ι j₀,
      (Finset.mem_filter.1 (hSall (Fintype.equivFin ι j₀))).2⟩
  have hD₂' : IsLogGerm (logCompletion (Localization.AtPrime y')) (fun m =>
      algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y')) (ρ (e₁ m)))
      p₀ (d + 2) := by
    rw [hfam2]
    exact logGenInv2_isLogGerm_comp hDy' (finCongr hcard)
  have hchar1 : ringChar (ResidueField (Localization.AtPrime y)) = ringChar (ResidueField O) := by
    have : Fact (ringChar (ResidueField O)).Prime := ⟨hp⟩
    have : CharP (ResidueField (Localization.AtPrime y)) (ringChar (ResidueField O)) := by
      rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (IsLocalRing.residue _),
        IsLocalRing.residue_eq_zero_iff, ← map_natCast (algebraMap O (Localization.AtPrime y))]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y _).2 hpy
    exact ringChar.eq _ _
  have hflat' : ((algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).comp
      ρ).Flat := RingHom.Flat.comp hflat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨hμ12, hv12, -⟩ := logBaseChange_sep gau hg ρ
    (LocalInvariant.isLocalCompletion_adicCompletion _)
    (LocalInvariant.isLocalCompletion_adicCompletion _) hflat' (logGenInv2_compHom_comp ρ) hmax
    (by rw [hchar1]; exact hsep) e₁ hD₁' hD₂'
  rw [hfam2, (logGenInv2_cast gau hcard _).2] at hμ12
  rw [hfam2, (logGenInv2_cast gau hcard _).1] at hv12
  have hμ1 : logMu (logCompletion (Localization.AtPrime y)) (fun m =>
      algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) (e₁ m)) =
      logOMu (Localization.AtPrime y) (logSub e y) := by
    rw [← hfam3, ← logOMu_eq_logMu]
    exact (hreindex _ (logSub e y) σh hy1).1
  have hv1 : logVal (logCompletion (Localization.AtPrime y)) (fun m =>
      algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) (e₁ m)) gau gau =
      logOVal gau (Localization.AtPrime y) (logSub e y) := by
    rw [← hfam3, ← logOVal_eq_logVal]
    exact (hreindex _ (logSub e y) σh hy1).2.1
  have hμD : logMu (logCompletion O) (logOFamily O e) = logOMu O e := (logOMu_eq_logMu e).symm
  have hvD : logVal (logCompletion O) (logOFamily O e) gau gau = logOVal gau O e :=
    (logOVal_eq_logVal e gau).symm
  have hdimD : ringKrullDim (logCompletion O ⧸ y') = 1 :=
    (Excellent.excFormalFibreDim_eq hO.excellent y y' hy'min).trans hdim
  obtain ⟨-, -, -, hΩ⟩ := logSpecial_io gau hg hD y' ⟨Fintype.equivFin ι j₀,
    (Finset.mem_filter.1 (hSall (Fintype.equivFin ι j₀))).2⟩ (Or.inl hdimD)
  have hΩeq := hΩ (by rw [hμ12, hμ1, hμ, hμD]) (by
    show (ofLex (logVal _ _ gau gau)).1 = (ofLex (logVal _ _ gau gau)).1
    rw [hv12, hv1, hvD]
    exact hc)
  rw [← hv1, ← hv12, ← hvD]
  show logInv2 _ _ gau gau = logInv2 _ _ gau gau
  let κ : Fin (Fintype.card ι) ≃ Fin S.card :=
    { toFun := fun j => (S.orderIsoOfFin rfl).symm ⟨j, hSall j⟩
      invFun := fun k => ((S.orderIsoOfFin rfl) k).1
      left_inv := fun j => by simp
      right_inv := fun k => by
        rw [OrderIso.symm_apply_eq] }
  have hext : ∀ ε : Fin S.card → ℝ, (fun j => if h : j ∈ S then
      ε ((S.orderIsoOfFin rfl).symm ⟨j, h⟩) else 0) = ε ∘ κ := fun ε =>
    funext fun j => by simp [hSall j, κ]
  simp only [logInv2]
  apply le_antisymm
  · refine le_iInf₂ fun ε' hε' => ?_
    have hm : ε' ∘ κ.symm ∈ logOmegaStar (logCompletion (Localization.AtPrime y'))
        (logSubFamily (logOFamily O e) y') gau := by
      rw [hΩeq, hext, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact hε'
    exact (iInf₂_le _ hm).trans_eq (by rw [Gauge.psi_comp_equiv])
  · refine le_iInf₂ fun ε hε => ?_
    have hm : ε ∘ κ ∈ logOmegaStar (logCompletion O) (logOFamily O e) gau := by
      rw [← hext]
      exact (hΩeq ε).1 hε
    exact (iInf₂_le _ hm).trans_eq (by rw [Gauge.psi_comp_equiv])

include hg in

private theorem logGenInv2_chain (hineq : LogOIneqProp.{u} gau p₀)
    (hreindex : LogOReindexProp.{u} gau p₀) (hmap : LogOMapRingEquivProp.{u} gau p₀) (n : ℕ) :
    ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
      ringKrullDim O = n → LogLocal p₀ d O e → ∀ (y : Ideal O) [y.IsPrime],
      y ≠ maximalIdeal O → (∀ j, e j ∈ y) →
      logOMu (Localization.AtPrime y) (logSub e y) = logOMu O e →
      (ofLex (logOVal gau (Localization.AtPrime y) (logSub e y))).1 = (ofLex (logOVal gau O e)).1 →
      (ofLex (logOVal gau (Localization.AtPrime y) (logSub e y))).2 =
        (ofLex (logOVal gau O e)).2 := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro O _ _ ι _ e hn hO y _ hym hall hμ hc
  have : IsNoetherianRing O := hO.excellent.1
  obtain ⟨j₀⟩ := hO.nonempty
  obtain ⟨y', ⟨hy'p, hyy', hy'm⟩, hy'max⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian O O)
      {P : Ideal O | P.IsPrime ∧ y ≤ P ∧ P ≠ maximalIdeal O} ⟨y, inferInstance, le_rfl, hym⟩
  have hall' : ∀ j, e j ∈ y' := fun j => hyy' (hall j)
  have hdim' : ringKrullDim (O ⧸ y') = 1 := logGenInv2_dim_one y' hy'm fun P hP hle => by
    by_cases hPm : P = maximalIdeal O
    · exact Or.inr hPm
    · left
      by_contra hne
      exact hy'max P ⟨hP, hyy'.trans hle, hPm⟩ (lt_of_le_of_ne hle (Ne.symm hne))
  obtain ⟨hL', hio1⟩ := hineq O e hO y' ⟨j₀, hall' j₀⟩
  obtain ⟨hLy, -⟩ := hineq O e hO y ⟨j₀, hall j₀⟩
  rcases eq_or_lt_of_le hyy' with h | h
  · subst h
    exact logGenInv2_step gau hg hreindex e hO y hall hdim' hLy hμ hc
  have hY : (y.map (algebraMap O (Localization.AtPrime y'))).IsPrime :=
    logGenInv2_map_isPrime y y' hyy'
  have hYc := logGenInv2_comap_map y y' hyy'
  have hallY : ∀ k : {j // e j ∈ y'},
      logSub e y' k ∈ y.map (algebraMap O (Localization.AtPrime y')) :=
    fun k => Ideal.mem_map_of_mem _ (hall k.1)
  obtain ⟨hLT, hio2⟩ := hineq _ (logSub e y') hL' (y.map (algebraMap O (Localization.AtPrime y')))
    ⟨⟨j₀, hall' j₀⟩, hallY _⟩
  obtain ⟨ψ, hψ⟩ := logGenInv2_locLoc y y' hyy'
  let τ : {k : {j // e j ∈ y'} // logSub e y' k ∈ y.map (algebraMap O (Localization.AtPrime y'))} ≃
      {j // e j ∈ y} :=
    { toFun := fun k => ⟨k.1.1, hall _⟩
      invFun := fun j => ⟨⟨j.1, hall' _⟩, hallY _⟩
      left_inv := fun k => rfl
      right_inv := fun j => rfl }
  obtain ⟨hμT, hvT⟩ := logGenInv2_transport gau hreindex hmap _ _ ψ τ (fun k => hψ _) hLT hLy
  obtain ⟨hμ', hc'⟩ := logGenInv2_sandwich hio1 (hio2.trans_eq (by rw [hμT, hvT])) hμ hc
  have hstep := logGenInv2_step gau hg hreindex e hO y' hall' hdim' hL' hμ' hc'
  have hm : (maximalIdeal O).height = n := by
    have h0 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [hn] at h0
    exact_mod_cast h0
  have : (maximalIdeal O).FiniteHeight := ⟨Or.inr (by rw [hm]; exact ENat.natCast_ne_top n)⟩
  have hlt' : Ideal.height y' < (maximalIdeal O).height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime
      (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hy'p.ne_top) hy'm)
  rw [hm] at hlt'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Ideal.height y' = k := ⟨(Ideal.height y').toNat, (ENat.natCast_toNat (ne_top_of_lt hlt')).symm⟩
  have hdimO' : ringKrullDim (Localization.AtPrime y') = k := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y' (Localization.AtPrime y'), hk]
    norm_cast
  have hklt : k < n := by
    rw [hk] at hlt'
    exact_mod_cast hlt'
  have hYm : y.map (algebraMap O (Localization.AtPrime y')) ≠ maximalIdeal (Localization.AtPrime y') := by
    intro hE
    have h1 := congrArg (Ideal.comap (algebraMap O (Localization.AtPrime y'))) hE
    have h2 : (maximalIdeal (Localization.AtPrime y')).comap (algebraMap O (Localization.AtPrime y')) =
        y' := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime y') y'
    rw [hYc, h2] at h1
    exact h.ne h1
  have hIH := IH k hklt (Localization.AtPrime y') (logSub e y') hdimO' hL' _ hYm hallY
    (hμT.symm.trans (hμ.trans hμ'.symm)) (by rw [← hvT, hc]; exact hc'.symm)
  rw [hvT, hIH, hstep]

end GenericLogInv2Helpers

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logGen_inv2_eq (hineq : LogOIneqProp.{u} gau p₀) (hreindex : LogOReindexProp.{u} gau p₀)
    (hmap : LogOMapRingEquivProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι]
    (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∀ (z : Ideal B) [z.IsPrime], q ≤ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          logOMu (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) =
              logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
          (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1 =
              (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1 →
          (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).2 =
            (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).2 := by
  intro B _ _ ι _ e q _ he hq _ z _ hqz hz hμ hc
  by_cases hzq : q = z
  · subst hzq
    rfl
  have hY : (q.map (algebraMap B (Localization.AtPrime z))).IsPrime :=
    logGenInv2_map_isPrime q z hqz
  have hYc := logGenInv2_comap_map q z hqz
  have hallY : ∀ j, algebraMap B (Localization.AtPrime z) (e j) ∈
      q.map (algebraMap B (Localization.AtPrime z)) := fun j => Ideal.mem_map_of_mem _ (he j)
  obtain ⟨j₀⟩ := hz.nonempty
  obtain ⟨hLT, -⟩ := hineq _ (fun j => algebraMap B (Localization.AtPrime z) (e j)) hz _
    ⟨j₀, hallY j₀⟩
  obtain ⟨ψ, hψ⟩ := logGenInv2_locLoc q z hqz
  obtain ⟨hμT, hvT⟩ := logGenInv2_transport gau hreindex hmap _ _ ψ
    (Equiv.subtypeUnivEquiv hallY) (fun k => hψ _) hLT hq
  have hYm : q.map (algebraMap B (Localization.AtPrime z)) ≠ maximalIdeal (Localization.AtPrime z) := by
    intro hE
    have h1 := congrArg (Ideal.comap (algebraMap B (Localization.AtPrime z))) hE
    have h2 : (maximalIdeal (Localization.AtPrime z)).comap (algebraMap B (Localization.AtPrime z)) =
        z := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime z) z
    rw [hYc, h2] at h1
    exact hzq h1
  have : IsNoetherianRing (Localization.AtPrime z) := hz.excellent.1
  obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim (Localization.AtPrime z)
  have h := logGenInv2_chain gau hg hineq hreindex hmap n _ _ hn hz _ hYm hallY
    (hμT.symm.trans hμ.symm) (by rw [← hvT]; exact hc.symm)
  rw [hvT]
  exact h.symm

end LargeCharacteristic.Mixed

end
