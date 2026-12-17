import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
import Desingularization.FunctorialResolution.FormalTubes.RowMinors
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

namespace ChartEmbedding

section

open Polynomial

lemma fittingIdeal_le_of_linearEquiv {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R N j := by
  unfold fittingIdeal
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hmap : Submodule.map (e : M →ₗ[R] N) (Submodule.span R (Set.range m)) =
      Submodule.span R (Set.range fun i => e (m i)) := by
    rw [Submodule.map_span]; congr 1; ext x; simp
  have hm' : Submodule.span R (Set.range (fun i => e (m i))) = ⊤ := by
    rw [← hmap, hm, Submodule.map_top]; exact LinearEquiv.range e
  refine le_iSup_of_le n (le_iSup_of_le (fun i => e (m i)) (le_iSup_of_le hm' ?_))
  refine Ideal.span_mono ?_
  rintro _ ⟨r, c, hr, rfl⟩
  refine ⟨r, c, fun a => ?_, rfl⟩
  have := congrArg e (hr a)
  simpa [map_sum, map_smul] using this

lemma fittingIdeal_congr_of_linearEquiv {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j = fittingIdeal R N j :=
  le_antisymm (fittingIdeal_le_of_linearEquiv e j) (fittingIdeal_le_of_linearEquiv e.symm j)

lemma fittingIdeal_eq_top_of_finrank {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : ℕ) (hV : Module.finrank K V = D) : fittingIdeal K V D = ⊤ := by
  classical
  let b : Module.Basis (Fin D) K V := Module.finBasisOfFinrankEq K V hV
  have hm : Submodule.span K (Set.range (fun i => b i)) = ⊤ := b.span_eq
  have : IsEmpty (Fin (D - D)) := by rw [Nat.sub_self]; infer_instance
  refine (Ideal.eq_top_iff_one _).2 ?_
  unfold fittingIdeal
  refine Submodule.mem_iSup_of_mem D (Submodule.mem_iSup_of_mem (fun i => b i) (Submodule.mem_iSup_of_mem hm ?_))
  refine Ideal.subset_span ⟨fun a => isEmptyElim a, Fin.castLEEmb (Nat.sub_le D D), fun a => isEmptyElim a, ?_⟩
  rw [Matrix.det_isEmpty]

lemma fittingIdeal_eq_top_of_finrank_fibres {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (D : ℕ)
    (h : ∀ P : PrimeSpectrum R,
      Module.finrank P.asIdeal.ResidueField (TensorProduct R P.asIdeal.ResidueField M) = D) :
    fittingIdeal R M D = ⊤ := by
  by_contra hne
  obtain ⟨Mx, hMx, hle⟩ := Ideal.exists_le_maximal _ hne
  let P : PrimeSpectrum R := ⟨Mx, hMx.isPrime⟩
  have hbc := fittingIdeal_baseChange R P.asIdeal.ResidueField M D inferInstance
  rw [fittingIdeal_eq_top_of_finrank D (h P)] at hbc
  have hbot : Ideal.map (algebraMap R P.asIdeal.ResidueField) (fittingIdeal R M D) ≤ ⊥ := by
    refine Ideal.map_le_iff_le_comap.2 (hle.trans fun x hx => ?_)
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).2 hx
  rw [← hbc] at hbot
  exact top_ne_bot (le_bot_iff.1 hbot)

theorem pow_mem_fittingIdeal_of_fibres {k B : Type u} [Field k] [CommRing B] [Algebra k B] (T : B) (D : ℕ)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hrel : letI := polynomialAlgebraOf (k := k) T; ∀ P : PrimeSpectrum (Localization.Away T),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away T) P.asIdeal.ResidueField
        (KaehlerDifferential k[X] (Localization.Away T))) = D) :
    letI := polynomialAlgebraOf (k := k) T; ∃ h : ℕ, T ^ h ∈ fittingIdeal B (KaehlerDifferential k[X] B) D := by
  letI := polynomialAlgebraOf (k := k) T
  have h1 := fittingIdeal_eq_top_of_finrank_fibres D hrel
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k[X] B (Localization.Away T)
  rw [← fittingIdeal_congr_of_linearEquiv hbc.equiv, fittingIdeal_baseChange B (Localization.Away T) _ D inferInstance] at h1
  have h2 : (1 : Localization.Away T) ∈ Ideal.map (algebraMap B (Localization.Away T))
      (fittingIdeal B (KaehlerDifferential k[X] B) D) := by rw [h1]; trivial
  obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers T) _).1 h2
  simp only [one_mul] at hxs
  obtain ⟨⟨c, hc⟩, hcs⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers T) _).1 hxs
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  have : T ^ (b + a) = T ^ b * x := by rw [pow_add, mul_comm]; simpa [mul_comm] using hcs
  rw [this]
  exact Ideal.mul_mem_left _ _ hx

end

section

open TensorProduct

theorem exists_dual_derivations_of_etale {k L : Type u} [Field k] [CommRing L] [Algebra k L] (n : ℕ) (z : Fin n → L)
    (h : @Algebra.Etale (MvPolynomial (Fin n) k) L _ _ (MvPolynomial.aeval z).toRingHom.toAlgebra) :
    ∃ d : Fin n → Derivation k L L, ∀ j i, d j (z i) = if i = j then 1 else 0 := by
  classical
  let alg : Algebra (MvPolynomial (Fin n) k) L := (MvPolynomial.aeval z).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) L := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap k L c = MvPolynomial.aeval z (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) L := inferInstance
  let B : Module.Basis (Fin n) L (Ω[L⁄k]) :=
    (Algebra.TensorProduct.basis L (KaehlerDifferential.mvPolynomialBasis k (Fin n))).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) L)
  have hB : ∀ i, B i = KaehlerDifferential.D k L (z i) := by
    intro i
    simp only [B, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
      KaehlerDifferential.mvPolynomialBasis_apply]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    show KaehlerDifferential.D k L (MvPolynomial.aeval z (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]
  refine ⟨fun j => (B.coord j).compDer (KaehlerDifferential.D k L), fun j i => ?_⟩
  show B.coord j (KaehlerDifferential.D k L (z i)) = _
  rw [← hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end

section

open MvPolynomial

section

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r dd : ℕ)

attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def renameForward : MvPolynomial (Fin (r + dd + 1)) k →+* MvPolynomial (Option (Fin r)) (MvPolynomial (Fin dd) k) :=
  eval₂Hom ((C : MvPolynomial (Fin dd) k →+* _).comp C)
    (Fin.cons (X none) (Fin.append (fun l' : Fin r => X (some l')) (fun i : Fin dd => C (X i))))

noncomputable def renameBackward : MvPolynomial (Option (Fin r)) (MvPolynomial (Fin dd) k) →+* MvPolynomial (Fin (r + dd + 1)) k :=
  eval₂Hom (eval₂Hom C (fun i : Fin dd => X (Fin.succ (Fin.natAdd r i))))
    (fun o => Option.elim o (X 0) (fun l' => X (Fin.succ (Fin.castAdd dd l'))))

lemma renameBackward_renameForward : (renameBackward (k := k) r dd).comp (renameForward r dd) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [renameForward, renameBackward]
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [renameForward, renameBackward]
    · refine Fin.addCases (fun l' => ?_) (fun i => ?_) l
      · simp [renameForward, renameBackward]
      · simp [renameForward, renameBackward]

lemma renameForward_renameBackward : (renameForward (k := k) r dd).comp (renameBackward r dd) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    induction c using MvPolynomial.induction_on with
    | C a => simp [renameForward, renameBackward]
    | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul] at hp ⊢
      rw [hp]
      simp [renameForward, renameBackward]
  · intro o
    cases o with
    | none => simp [renameForward, renameBackward]
    | some l' => simp [renameForward, renameBackward]

noncomputable def renameEquiv : MvPolynomial (Fin (r + dd + 1)) k ≃+* MvPolynomial (Option (Fin r)) (MvPolynomial (Fin dd) k) :=
  RingEquiv.ofRingHom (renameForward r dd) (renameBackward r dd) (renameForward_renameBackward r dd) (renameBackward_renameForward r dd)

theorem etale_localization_polynomial_chart (τ : Fin dd → S)
    (hτ : (MvPolynomial.aeval τ : MvPolynomial (Fin dd) k →ₐ[k] S).toRingHom.Etale) (a b : Fin r) :
    letI : Algebra k (Localization.Away (MvPolynomial.X (some a) * MvPolynomial.X (some b) : MvPolynomial (Option (Fin r)) S)) :=
      ((algebraMap (MvPolynomial (Option (Fin r)) S) (Localization.Away (MvPolynomial.X (some a) * MvPolynomial.X (some b) : MvPolynomial (Option (Fin r)) S))).comp
        ((MvPolynomial.C : S →+* MvPolynomial (Option (Fin r)) S).comp (algebraMap k S))).toAlgebra
    @Algebra.Etale (MvPolynomial (Fin (r + dd + 1)) k) (Localization.Away (MvPolynomial.X (some a) * MvPolynomial.X (some b) : MvPolynomial (Option (Fin r)) S)) _ _
      (MvPolynomial.aeval (Fin.cons (algebraMap (MvPolynomial (Option (Fin r)) S) _ (MvPolynomial.X none))
        (fun l : Fin (r + dd) => algebraMap (MvPolynomial (Option (Fin r)) S) _
          (Fin.append (fun l' : Fin r => (MvPolynomial.X (some l') : MvPolynomial (Option (Fin r)) S))
            (fun i : Fin dd => MvPolynomial.C (τ i)) l)) : Fin (r + dd + 1) → _)).toRingHom.toAlgebra := by
  set xf : MvPolynomial (Option (Fin r)) S := X (some a) * X (some b)
  set g₁ := (MvPolynomial.aeval τ : MvPolynomial (Fin dd) k →ₐ[k] S).toRingHom with hg₁
  letI : Algebra (MvPolynomial (Fin dd) k) S := g₁.toAlgebra
  have hτ' : (algebraMap (MvPolynomial (Fin dd) k) S).Etale := hτ
  have h1 : (algebraMap (MvPolynomial (Option (Fin r)) (MvPolynomial (Fin dd) k))
      (MvPolynomial (Option (Fin r)) S)).Etale :=
    RingHom.Etale.isStableUnderBaseChange (MvPolynomial (Fin dd) k) S
      (MvPolynomial (Option (Fin r)) (MvPolynomial (Fin dd) k)) (MvPolynomial (Option (Fin r)) S) hτ'
  have h2 : (algebraMap (MvPolynomial (Option (Fin r)) S) (Localization.Away xf)).Etale := by
    rw [RingHom.etale_algebraMap]; infer_instance
  have h3 := RingHom.Etale.stableUnderComposition _ _ h1 h2
  have h4 := RingHom.Etale.respectsIso.2 _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.renameEquiv (k := k) r dd) h3
  show RingHom.Etale _
  convert h4 using 1
  rw [MvPolynomial.algebraMap_def]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.renameEquiv, renameForward, RingHom.algebraMap_toAlgebra, g₁]
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.renameEquiv, renameForward]
    · refine Fin.addCases (fun l' => ?_) (fun i => ?_) l
      · simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.renameEquiv, renameForward]
      · simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.renameEquiv, renameForward, RingHom.algebraMap_toAlgebra, g₁]

end

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}

noncomputable def frobeniusImageHomOfLevel {Λ : Type*} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0) :
    powerSubalgebra k Q.baseIdeal q →+* Λ :=
  (Ideal.Quotient.lift (Q.baseIdeal ^ m) (F.comp (algebraMap A Q.bigradedAlgebra)) hlev).comp (κ : powerSubalgebra k Q.baseIdeal q →+* A ⧸ Q.baseIdeal ^ m)

lemma frobeniusImageHomOfLevel_spec {Λ : Type*} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (c : powerSubalgebra k Q.baseIdeal q) : F (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = frobeniusImageHomOfLevel (κ := κ) F hlev c := by
  unfold frobeniusImageHomOfLevel
  rw [RingHom.comp_apply]
  conv_rhs => rw [show ((κ : powerSubalgebra k Q.baseIdeal q →+* A ⧸ Q.baseIdeal ^ m) c) = Ideal.Quotient.mk _ (quotientLift _ (κ c)) from
    (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm]
  rw [Ideal.Quotient.lift_mk]
  rfl

lemma exists_jetGenerator_ne_zero (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (F : Q.bigradedAlgebra →+* Λ) (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (D : ℕ × ℕ → Prop) (hD0 : ¬ D 0) (hDadd : ∀ a b, D (a + b) → D a ∨ D b)
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hD : D ν) (hne : F (Q.generator hx) ≠ 0) :
    ∃ i, D (J.degree i) ∧ F (Q.generator (hJ.1 i)) ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  apply hne
  have := eval_bigradedGenerator_mem_of_low_degree Q F ⊥ J.degreeBound hpres.1 D hD0 hDadd (fun ν' x' hx' hlow hD' => by
    obtain ⟨D', hD''⟩ := jetRepresents_exists hJ hlow hx'
    rw [eval_bigradedGenerator_of_jetRepresents hJ (frobeniusImageHomOfLevel (κ := κ) F hlev) F hlev (frobeniusImageHomOfLevel_spec F hlev) hx' hD'', Ideal.mem_bot]
    unfold jetValue
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · show _ * F (Q.generator (hJ.1 i)) = 0
      rw [hc i (h ▸ hD'), mul_zero]
    · rfl) hx hD
  exact (Ideal.mem_bot).1 this

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]

lemma eval_algebraMap_eq_zero_of_mem (Q : BigradedData A K) (𝔞 : Ideal A) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hQ : IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal) {Λ : Type u} [Field Λ] (P : Q.FibrePoint Λ) (hT : P.HasParameter 0) :
    ∀ x ∈ Q.baseIdeal, P.eval (algebraMap A Q.bigradedAlgebra x) = 0 := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hu' : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) := by rw [map_mul]; exact hu
  let evC : Q.Chart h₁ h₂ →+* Λ := IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hu'
  have hC : ∀ s, evC (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) = P.eval s := fun s =>
    IsLocalization.Away.lift_eq _ hu' s
  have hT0 : evC (Q.chartParameter h₁ h₂) = 0 := by
    rw [rees_chart_exceptionalGenerator_eq, map_mul, hC, map_mul, hT 0 n' m₂ h₂, zero_mul, zero_mul, zero_mul]
  have hmap := (rees_chart_ideal_principal_nonZeroDivisor A K 𝔞 Q.baseIdeal a b ha hb Q hQ n n' m₁ m₂ h₁ h₂).2
  intro x hx
  have h1 : algebraMap A (Q.Chart h₁ h₂) x ∈ Ideal.span {Q.chartParameter h₁ h₂} := by
    rw [← hmap]; exact Ideal.mem_map_of_mem _ hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  rw [← hC, ← IsScalarTower.algebraMap_apply, ← hz, map_mul, hT0, mul_zero]

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]

lemma isReduced_of_isLocalization [IsReduced A] [IsLocalization (nonZeroDivisors A) K] : IsReduced K :=
  isReduced_of_injective (IsLocalization.algEquiv (nonZeroDivisors A) K (Localization (nonZeroDivisors A)))
    (AlgEquiv.injective _)

noncomputable def bidegreeEmbedding : ℕ × ℕ →+ (Fin 2 →₀ ℕ) :=
  (Finsupp.singleAddHom 0).comp (AddMonoidHom.fst ℕ ℕ) + (Finsupp.singleAddHom 1).comp (AddMonoidHom.snd ℕ ℕ)

lemma bidegreeEmbedding_injective : Function.Injective bidegreeEmbedding := by
  intro x y h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [bidegreeEmbedding] at h0 h1
  exact Prod.ext h0 h1

lemma isReduced_chart [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : IsReduced (Q.Chart h₁ h₂) := by
  haveI := isReduced_of_isLocalization (A := A) (K := K)
  haveI : IsReduced (AddMonoidAlgebra K (Fin 2 →₀ ℕ)) := (inferInstance : IsReduced (MvPolynomial (Fin 2) K))
  haveI : IsReduced (AddMonoidAlgebra K (ℕ × ℕ)) :=
    isReduced_of_injective (AddMonoidAlgebra.mapDomainRingHom K bidegreeEmbedding) (AddMonoidAlgebra.mapDomain_injective bidegreeEmbedding_injective)
  haveI : IsReduced Q.bigradedAlgebra := isReduced_of_injective Q.bigradedAlgebra.val Subtype.val_injective
  exact instIsReducedLocalization _

variable {Q : BigradedData A K} {q r : ℕ} (σ : powerSubalgebra k Q.baseIdeal q →+* A) (w : Fin r → K) (deg : Fin r → ℕ × ℕ)
  (hw : ∀ l, w l ∈ Q.piece (deg l))

lemma chartPolynomialEval_X_some {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (l : Fin r) :
    chartPolynomialEval Q σ w deg hw h₁ h₂ (MvPolynomial.X (some l)) = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (hw l)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma chartPolynomialEval_X_none {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    chartPolynomialEval Q σ w deg hw h₁ h₂ (MvPolynomial.X none) = Q.chartParameter h₁ h₂ :=
  MvPolynomial.eval₂Hom_X' _ _ _

lemma chartPolynomialEval_C {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (c : powerSubalgebra k Q.baseIdeal q) :
    chartPolynomialEval Q σ w deg hw h₁ h₂ (MvPolynomial.C c) = algebraMap A (Q.Chart h₁ h₂) (σ c) :=
  MvPolynomial.eval₂Hom_C _ _ _

variable {i j : Fin r} {a' b' : ℕ} (h₁ : w i ∈ Q.piece (a' + 1, 0)) (h₂ : w j ∈ Q.piece (0, b' + 1))
  (hi : deg i = (a' + 1, 0)) (hj : deg j = (0, b' + 1))

include hi hj in
lemma chartPolynomialEval_X_mul_X : chartPolynomialEval Q σ w deg hw h₁ h₂ (MvPolynomial.X (some i) * MvPolynomial.X (some j)) =
    algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) := by
  rw [map_mul, chartPolynomialEval_X_some, chartPolynomialEval_X_some, ← map_mul, bigradedGenerator_congr Q hi rfl (hw i) h₁, bigradedGenerator_congr Q hj rfl (hw j) h₂]

include hi hj in
lemma isUnit_chartPolynomialEval_X_mul_X : IsUnit (chartPolynomialEval Q σ w deg hw h₁ h₂ (MvPolynomial.X (some i) * MvPolynomial.X (some j))) := by
  rw [chartPolynomialEval_X_mul_X σ w deg hw h₁ h₂ hi hj]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def chartPolynomialMapAway :
    Localization.Away (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q r) →+* Q.Chart h₁ h₂ :=
  IsLocalization.Away.lift _ (isUnit_chartPolynomialEval_X_mul_X σ w deg hw h₁ h₂ hi hj)

lemma chartPolynomialMapAway_algebraMap (x : ChartPolynomialRing k Q.baseIdeal q r) :
    chartPolynomialMapAway σ w deg hw h₁ h₂ hi hj (algebraMap _ _ x) = chartPolynomialEval Q σ w deg hw h₁ h₂ x :=
  IsLocalization.Away.lift_eq _ _ _

lemma chartPolynomialMapAway_invSelf : chartPolynomialMapAway σ w deg hw h₁ h₂ hi hj (IsLocalization.Away.invSelf
      (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q r)) =
    IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) := by
  have h1 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * chartPolynomialMapAway σ w deg hw h₁ h₂ hi hj (IsLocalization.Away.invSelf
      (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q r)) = 1 := by
    rw [← chartPolynomialEval_X_mul_X σ w deg hw h₁ h₂ hi hj, ← chartPolynomialMapAway_algebraMap σ w deg hw h₁ h₂ hi hj, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have h2 : algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) = 1 :=
    IsLocalization.Away.mul_invSelf _
  calc _ = (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) * chartPolynomialMapAway σ w deg hw h₁ h₂ hi hj
        (IsLocalization.Away.invSelf (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q r)) := by
          rw [h2, one_mul]
    _ = IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) := by rw [mul_comm (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)), mul_assoc, h1, mul_one]

lemma chartPolynomialMapAway_surjective_mod (Jc : Ideal (Q.Chart h₁ h₂))
    (hkey : ∀ s : Q.bigradedAlgebra, ∃ e, algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s - chartPolynomialEval Q σ w deg hw h₁ h₂ e ∈ Jc) :
    ∀ b, ∃ a, b - chartPolynomialMapAway σ w deg hw h₁ h₂ hi hj a ∈ Jc := by
  intro b
  obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) b
  obtain ⟨e, he⟩ := hkey s
  refine ⟨algebraMap _ _ e * IsLocalization.Away.invSelf
    (MvPolynomial.X (some i) * MvPolynomial.X (some j) : ChartPolynomialRing k Q.baseIdeal q r) ^ n, ?_⟩
  rw [map_mul, map_pow, chartPolynomialMapAway_algebraMap, chartPolynomialMapAway_invSelf]
  have hb : b = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ n := by
    rw [← hs, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  rw [hb, ← sub_mul]
  exact Jc.mul_mem_right _ he

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  (hJ : Q.IsJetBasis q m κ J w) (σ : powerSubalgebra k Q.baseIdeal q →+* A) (hσ : ∀ c, Ideal.Quotient.mk _ (σ c) = κ c)
  {C : Type u} [CommRing C] (ι : Q.bigradedAlgebra →+* C) (φ : ChartPolynomialRing k Q.baseIdeal q J.rank →+* C)
  (hφC : ∀ c, φ (MvPolynomial.C c) = ι (algebraMap A Q.bigradedAlgebra (σ c)))
  (hφX : ∀ l, φ (MvPolynomial.X (some l)) = ι (Q.generator (hJ.1 l)))
  (Jc : Ideal C) (hIS : ∀ a ∈ Q.baseIdeal ^ m, ι (algebraMap A Q.bigradedAlgebra a) ∈ Jc)

include hσ hφC hφX hIS in
lemma exists_polynomial_sub_mem_of_low_degree {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hlow : ν.1 + ν.2 ≤ J.degreeBound) :
    ∃ e, ι (Q.generator hx) - φ e ∈ Jc := by
  classical
  let G : Q.bigradedAlgebra →+* C ⧸ Jc := (Ideal.Quotient.mk Jc).comp ι
  have hlevG : ∀ a ∈ Q.baseIdeal ^ m, G (algebraMap A Q.bigradedAlgebra a) = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hIS a ha)
  have hσG : ∀ c, frobeniusImageHomOfLevel (κ := κ) G hlevG c = Ideal.Quotient.mk Jc (ι (algebraMap A Q.bigradedAlgebra (σ c))) := by
    intro c
    rw [← frobeniusImageHomOfLevel_spec G hlevG c]
    show Ideal.Quotient.mk Jc (ι (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c)))) = _
    rw [Ideal.Quotient.eq, ← map_sub, ← map_sub]
    apply hIS
    rw [← Ideal.Quotient.eq, hσ]
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective _
  obtain ⟨D', hD'⟩ := jetRepresents_exists hJ hlow hx
  refine ⟨∑ l, if J.degree l = ν then MvPolynomial.C (D' l) * MvPolynomial.X (some l) else 0, ?_⟩
  rw [← Ideal.Quotient.eq]
  have := eval_bigradedGenerator_of_jetRepresents hJ (frobeniusImageHomOfLevel (κ := κ) G hlevG) G hlevG (frobeniusImageHomOfLevel_spec G hlevG) hx hD'
  change G (Q.generator hx) = _
  rw [this]
  unfold jetValue
  rw [RingHom.map_finsetSum, RingHom.map_finsetSum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [map_mul, map_mul, hφC, hφX, hσG]
    rfl
  · rw [map_zero, map_zero]

include hσ hφC hφX hIS in
lemma exists_polynomial_sub_mem (hpres : Q.IsPresentedInDegree J.degreeBound) (s : Q.bigradedAlgebra) : ∃ e, ι s - φ e ∈ Jc := by
  have hs : s.1 ∈ Algebra.adjoin A
      {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ J.degreeBound ∧ f = bigradedMonomial ν x} := by
    rw [hpres.1]; exact s.2
  suffices H : ∀ f (hf : f ∈ Algebra.adjoin A
      {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ J.degreeBound ∧ f = bigradedMonomial ν x}),
      ∀ hf' : f ∈ Q.bigradedAlgebra, ∃ e, ι ⟨f, hf'⟩ - φ e ∈ Jc from H s.1 hs s.2
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    intro hf'
    obtain ⟨ν, x, hx, hlow, rfl⟩ := hf
    exact exists_polynomial_sub_mem_of_low_degree hJ σ hσ ι φ hφC hφX Jc hIS hx hlow
  | algebraMap a =>
    intro hf'
    obtain ⟨e, he⟩ := exists_polynomial_sub_mem_of_low_degree hJ σ hσ ι φ hφC hφX Jc hIS (Submodule.smul_mem _ a Q.one_mem_piece) (by simp)
    refine ⟨e, ?_⟩
    have h' : (⟨algebraMap A _ a, hf'⟩ : Q.bigradedAlgebra) = Q.generator (Submodule.smul_mem _ a Q.one_mem_piece) := by
      rw [← algebraMap_eq_bigradedGenerator]; exact Subtype.ext (by simp)
    rw [h']
    exact he
  | add f g hf hg ihf ihg =>
    intro hf'
    have hf1 : f ∈ Q.bigradedAlgebra := by rw [← hpres.1]; exact hf
    have hg1 : g ∈ Q.bigradedAlgebra := by rw [← hpres.1]; exact hg
    obtain ⟨e, he⟩ := ihf hf1
    obtain ⟨e', he'⟩ := ihg hg1
    refine ⟨e + e', ?_⟩
    have h' : (⟨f + g, hf'⟩ : Q.bigradedAlgebra) = ⟨f, hf1⟩ + ⟨g, hg1⟩ := Subtype.ext (by simp)
    rw [h', RingHom.map_add, RingHom.map_add, add_sub_add_comm]
    exact Jc.add_mem he he'
  | mul f g hf hg ihf ihg =>
    intro hf'
    have hf1 : f ∈ Q.bigradedAlgebra := by rw [← hpres.1]; exact hf
    have hg1 : g ∈ Q.bigradedAlgebra := by rw [← hpres.1]; exact hg
    obtain ⟨e, he⟩ := ihf hf1
    obtain ⟨e', he'⟩ := ihg hg1
    refine ⟨e * e', ?_⟩
    have h' : (⟨f * g, hf'⟩ : Q.bigradedAlgebra) = ⟨f, hf1⟩ * ⟨g, hg1⟩ := Subtype.ext (by simp)
    rw [h', map_mul, map_mul]
    have e1 : ι ⟨f, hf1⟩ * ι ⟨g, hg1⟩ - φ e * φ e' =
      (ι ⟨f, hf1⟩ - φ e) * ι ⟨g, hg1⟩ + φ e * (ι ⟨g, hg1⟩ - φ e') := by ring
    rw [e1]
    exact Jc.add_mem (Jc.mul_mem_right _ he) (Jc.mul_mem_left _ he')

end

end ChartEmbedding

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
