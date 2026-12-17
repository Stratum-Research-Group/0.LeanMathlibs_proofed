import LargeCharacteristic.Stage.PhaseOneB
import LargeCharacteristic.Stage.Localisation

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] {r : ℕ}

theorem centreIdealLocalisation_mem_minimalPrimes_iff (st : AffineStage R r)
    (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ) (h : PhaseOneSetting I st io₀)
    (n : Ideal st.algebra) :
    n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes ↔
      n ∈ st.phaseOneSigma I io₀ ep₀ ∧
        ∀ q ∈ st.phaseOneSigma I io₀ ep₀, q ≤ n → q = n := by
  obtain ⟨hmin, hiff⟩ := phaseOne_minimalPrimes_sigma I st io₀ ep₀ h
  constructor
  · intro hn
    refine ⟨hmin hn, fun q hq hqn => le_antisymm hqn ?_⟩
    obtain ⟨hqp, -, hsq⟩ := (hiff q).1 hq
    exact hn.2 ⟨hqp, hsq⟩ hqn
  · rintro ⟨hn, hmn⟩
    obtain ⟨hnp, -, hsn⟩ := (hiff n).1 hn
    obtain ⟨m, hm, hmn'⟩ := Ideal.exists_minimalPrimes_le hsn
    rw [← hmn m (hmin hm) hmn']
    exact hm

section Local

variable {st : AffineStage R r} {st' : AffineStage R' r} (ρ : R →+* R')
  (φ : st.algebra →+* st'.algebra)
  (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
    (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))

include hφ in
theorem centreIdealLocalisation_map_algebraMap (t : R) :
    φ (algebraMap R st.algebra t) = algebraMap R' st'.algebra (ρ t) := by
  classical
  apply Subtype.ext
  refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
  rw [hφ]
  show ρ ((algebraMap R (Laurent R r) t).coeff l) = (algebraMap R' (Laurent R' r) (ρ t)).coeff l
  simp only [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    map_mul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

include hφ in
theorem centreIdealLocalisation_map_algebraMap_k
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (c : k) :
    φ (algebraMap k st.algebra c) = algebraMap k st'.algebra c := by
  rw [IsScalarTower.algebraMap_apply k R st.algebra, centreIdealLocalisation_map_algebraMap ρ φ hφ,
    hρk, ← IsScalarTower.algebraMap_apply]

include hφ in
theorem centreIdealLocalisation_map_tauElem (j : Fin r) : φ (st.tauElem j) = st'.tauElem j := by
  classical
  apply Subtype.ext
  refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
  rw [hφ]
  simp only [AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> simp

include hφ in

theorem centreIdealLocalisation_exists_algEquiv
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q' : Ideal st'.algebra) [q'.IsPrime] [(q'.comap φ).IsPrime] :
    ∃ e : Localization.AtPrime (q'.comap φ) ≃ₐ[k] Localization.AtPrime q', ∀ x : st.algebra,
      e (algebraMap st.algebra _ x) = algebraMap st'.algebra (Localization.AtPrime q') (φ x) := by
  let _ := φ.toAlgebra
  have := hloc
  have : IsLocalization.AtPrime (Localization.AtPrime q') (q'.comap (algebraMap st.algebra st'.algebra)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap R st.algebra g)) (Localization.AtPrime q') q'
  let e0 : Localization.AtPrime (q'.comap φ) ≃ₐ[st.algebra] Localization.AtPrime q' :=
    IsLocalization.algEquiv (q'.comap (algebraMap st.algebra st'.algebra)).primeCompl _ _
  have he0 : ∀ x : st.algebra, e0 (algebraMap st.algebra _ x) =
      algebraMap st'.algebra (Localization.AtPrime q') (φ x) := fun x => by
    rw [e0.commutes, IsScalarTower.algebraMap_apply st.algebra st'.algebra (Localization.AtPrime q')]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) (fun c => ?_), he0⟩
  show e0 (algebraMap k _ c) = _
  rw [IsScalarTower.algebraMap_apply k st.algebra (Localization.AtPrime (q'.comap φ)), he0,
    centreIdealLocalisation_map_algebraMap_k ρ φ hφ hρk, ← IsScalarTower.algebraMap_apply]

include hφ in
theorem centreIdealLocalisation_exists_algEquiv'
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q : Ideal st.algebra) [q.IsPrime] (q' : Ideal st'.algebra) [q'.IsPrime] (hqq : q'.comap φ = q) :
    ∃ e : Localization.AtPrime q ≃ₐ[k] Localization.AtPrime q', ∀ x : st.algebra,
      e (algebraMap st.algebra _ x) = algebraMap st'.algebra (Localization.AtPrime q') (φ x) := by
  subst hqq
  exact centreIdealLocalisation_exists_algEquiv ρ φ hφ hρk g hloc q'

include hφ in

theorem centreIdealLocalisation_transfer
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (q : Ideal st.algebra) (hq : q.IsPrime) (q' : Ideal st'.algebra) (hq' : q'.IsPrime)
    (hqq : q'.comap φ = q) (hE : EFTLocal k d (Localization.AtPrime q)) :
    st'.ioAt I q' hq' = st.ioAt I q hq ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : st.algebra,
        (algebraMap st'.algebra (Localization.AtPrime q') (φ x) ∈
            I.ideal (Localization.AtPrime q') b ↔
          algebraMap st.algebra (Localization.AtPrime q) x ∈ I.ideal (Localization.AtPrime q) b)) ∧
      st'.epAt I q' hq' = st.epAt I q hq := by
  obtain ⟨e, he⟩ := centreIdealLocalisation_exists_algEquiv' ρ φ hφ hρk g hloc q q' hqq
  obtain ⟨hmu, hinv, hideal, -⟩ := I.map_algEquiv _ _ e hE
  have hid : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : st.algebra,
      (algebraMap st'.algebra (Localization.AtPrime q') (φ x) ∈
          I.ideal (Localization.AtPrime q') b ↔
        algebraMap st.algebra (Localization.AtPrime q) x ∈ I.ideal (Localization.AtPrime q) b) := by
    intro b hb hb' x
    rw [hideal b hb hb', ← he, Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨y, hy, hey⟩
      obtain rfl := e.injective hey
      exact hy
    · intro hx
      exact ⟨_, hx, rfl⟩
  refine ⟨?_, hid, ?_⟩
  · simp only [AffineStage.ioAt, StageInvariant.io, hmu, hinv]
  · funext j
    simp only [AffineStage.epAt]
    congr 1
    ext b
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hb => and_congr_right fun hb' => ?_
    rw [← centreIdealLocalisation_map_tauElem ρ φ hφ j]
    exact hid b hb hb' _

include hφ in
theorem centreIdealLocalisation_isPoint_iff (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (q' : Ideal st'.algebra) [q'.IsPrime] :
    st'.IsPoint q' ↔ st.IsPoint (q'.comap φ) := by
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization st.algebra_isGraded
    st'.algebra_isGraded ρ φ hφ g hloc q'
  simp only [AffineStage.IsPoint, IsStagePoint, IsGoodPrime, hlam, hdeg, hhom]
  exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩

include hφ in
theorem centreIdealLocalisation_mem_sigma_iff
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)
    (h : PhaseOneSetting I st io₀) (q' : Ideal st'.algebra) [hq' : q'.IsPrime] :
    q' ∈ st'.phaseOneSigma I io₀ ep₀ ↔ q'.comap φ ∈ st.phaseOneSigma I io₀ ep₀ := by
  have hq : (q'.comap φ).IsPrime := inferInstance
  constructor
  · rintro ⟨hq0, hpt, hio, hep⟩
    have hpt' := (centreIdealLocalisation_isPoint_iff ρ φ hφ g hloc hlam q').1 hpt
    obtain ⟨h1, -, h3⟩ := centreIdealLocalisation_transfer I ρ φ hφ hρk g hloc _ hq q' hq' rfl
      (h.eft _ hpt')
    exact ⟨hq, hpt', h1.symm.trans hio, h3.symm.trans hep⟩
  · rintro ⟨hq0, hpt, hio, hep⟩
    obtain ⟨h1, -, h3⟩ := centreIdealLocalisation_transfer I ρ φ hφ hρk g hloc _ hq q' hq' rfl
      (h.eft _ hpt)
    exact ⟨hq', (centreIdealLocalisation_isPoint_iff ρ φ hφ g hloc hlam q').2 hpt, h1.trans hio,
      h3.trans hep⟩

include hφ in

theorem centreIdealLocalisation_minimalPrimes
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)
    (h : PhaseOneSetting I st io₀) (h' : PhaseOneSetting I st' io₀) :
    (∀ n' ∈ (st'.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes,
      n'.comap φ ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes) ∧
    (∀ n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes, algebraMap R st.algebra g ∉ n →
      (n.map φ).IsPrime ∧ (n.map φ).comap φ = n ∧
        n.map φ ∈ (st'.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes) := by
  let _ := φ.toAlgebra
  have := hloc
  set M := Submonoid.powers (algebraMap R st.algebra g)
  have hunit : IsUnit (φ (algebraMap R st.algebra g)) :=
    IsLocalization.Away.algebraMap_isUnit (S := st'.algebra) (algebraMap R st.algebra g)
  have hext : ∀ q : Ideal st.algebra, q.IsPrime → algebraMap R st.algebra g ∉ q →
      (q.map φ).IsPrime ∧ (q.map φ).comap φ = q := by
    intro q hq hgq
    have hd : Disjoint (M : Set st.algebra) q := by
      refine Set.disjoint_left.2 fun x hx hxq => ?_
      obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hx
      exact hgq (hq.mem_of_pow_mem _ hxq)
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M st'.algebra q hq hd,
      IsLocalization.under_map_of_isPrime_disjoint M st'.algebra hq hd⟩
  have hgnot : ∀ q' : Ideal st'.algebra, q'.IsPrime → algebraMap R st.algebra g ∉ q'.comap φ :=
    fun q' hq' hg => hq'.ne_top (Ideal.eq_top_of_isUnit_mem _ hg hunit)
  constructor
  · intro n' hn'
    have hn'p : n'.IsPrime := hn'.1.1
    rw [centreIdealLocalisation_mem_minimalPrimes_iff I st' io₀ ep₀ h'] at hn'
    rw [centreIdealLocalisation_mem_minimalPrimes_iff I st io₀ ep₀ h]
    obtain ⟨hn'S, hmin'⟩ := hn'
    refine ⟨(centreIdealLocalisation_mem_sigma_iff I ρ φ hφ hρk g hloc hlam io₀ ep₀ h n').1 hn'S,
      fun q hq hqn => ?_⟩
    have hqp : q.IsPrime := hq.1
    obtain ⟨hq'p, hcq⟩ := hext q hqp (fun hg => hgnot n' hn'p (hqn hg))
    have hq'S : q.map φ ∈ st'.phaseOneSigma I io₀ ep₀ :=
      (centreIdealLocalisation_mem_sigma_iff I ρ φ hφ hρk g hloc hlam io₀ ep₀ h (q.map φ)).2
        (by rw [hcq]; exact hq)
    have := hmin' _ hq'S (Ideal.map_le_iff_le_comap.2 hqn)
    rw [← hcq, this]
  · intro n hn hgn
    have hnp : n.IsPrime := hn.1.1
    obtain ⟨hn'p, hcn⟩ := hext n hnp hgn
    refine ⟨hn'p, hcn, ?_⟩
    rw [centreIdealLocalisation_mem_minimalPrimes_iff I st io₀ ep₀ h] at hn
    rw [centreIdealLocalisation_mem_minimalPrimes_iff I st' io₀ ep₀ h']
    obtain ⟨hnS, hmin⟩ := hn
    refine ⟨(centreIdealLocalisation_mem_sigma_iff I ρ φ hφ hρk g hloc hlam io₀ ep₀ h (n.map φ)).2
      (by rw [hcn]; exact hnS), fun q' hq' hq'n => ?_⟩
    have hq'p : q'.IsPrime := hq'.1
    have hc := hmin _ ((centreIdealLocalisation_mem_sigma_iff I ρ φ hφ hρk g hloc hlam io₀ ep₀ h
      q').1 hq') (by rw [← hcn]; exact Ideal.comap_mono hq'n)
    have hmc : (q'.comap φ).map φ = q' := IsLocalization.map_under M st'.algebra q'
    rw [← hmc, hc]

include hφ in

theorem centreIdealLocalisation_map_eq
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c) (g : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away (algebraMap R st.algebra g) st'.algebra)
    (hlam : st'.lam = st.lam) (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)
    (h : PhaseOneSetting I st io₀) (h' : PhaseOneSetting I st' io₀) (a : ℝ) (ha : 0 < a)
    (ha' : a ≤ 1) :
    st'.phaseOneCentreIdeal I io₀ ep₀ a = (st.phaseOneCentreIdeal I io₀ ep₀ a).map φ := by
  classical
  obtain ⟨hA, hB⟩ := centreIdealLocalisation_minimalPrimes I ρ φ hφ hρk g hloc hlam io₀ ep₀ h h'
  have := h.noetherian
  have := h.finiteType
  have := h'.noetherian
  have := h'.finiteType
  have hmem := phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io (a := a)
  have hmem' := phaseOneSigma_mem_centreIdeal_iff I st' io₀ ep₀ h'.s1 h'.s5 h'.eft h'.le_io (a := a)
  have hmin := (phaseOne_minimalPrimes_sigma I st io₀ ep₀ h).1
  have hnoeth := phaseOneSigma_isNoetherianRing st h.s1
  let _ := φ.toAlgebra
  have := hloc
  set g' := algebraMap R st.algebra g with hg'
  have hunit : IsUnit (φ g') := IsLocalization.Away.algebraMap_isUnit (S := st'.algebra) g'
  apply le_antisymm
  · intro x' hx'
    rw [hmem'] at hx'
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers g') x'
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 y.2
    have hxm : x' * φ g' ^ m = φ x := by
      rw [← map_pow, hm]
      exact hxy
    have hK : ∀ (n : Ideal st.algebra) (hn : n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes),
        ∃ K : ℕ, g' ^ K * x ∈
          (haveI : n.IsPrime := Ideal.IsMinimalPrime.isPrime hn
          (I.ideal (Localization.AtPrime n) a).comap
            (algebraMap st.algebra (Localization.AtPrime n))) := by
      intro n hn
      have hnp : n.IsPrime := hn.1.1
      by_cases hgn : g' ∈ n
      · obtain ⟨K, hK⟩ := phaseOneSigma_pow_mem_of_minimal I st io₀ ep₀ h.s1 h.s5 h.eft h.le_io
          ha ha' n hn g' hgn
        refine ⟨K, ?_⟩
        rw [Ideal.mem_comap, map_mul]
        exact Ideal.mul_mem_right _ _ hK
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_mul, Ideal.mem_comap]
        obtain ⟨hn'p, hcn, hn'min⟩ := hB n hn hgn
        have h1 := hx' (n.map φ) hn'min
        have h2 : algebraMap st'.algebra (Localization.AtPrime (n.map φ)) (φ x) ∈
            I.ideal (Localization.AtPrime (n.map φ)) a := by
          rw [← hxm, map_mul]
          exact Ideal.mul_mem_right _ _ h1
        have hnpt : st.IsPoint n := (hmin hn).2.1
        exact ((centreIdealLocalisation_transfer I ρ φ hφ hρk g hloc n hnp (n.map φ) hn'p hcn
          (h.eft n hnpt)).2.1 a ha ha' x).1 h2
    choose K hK using hK
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra
      (st.phaseOneSigmaIdeal I io₀ ep₀)
    let F : Ideal st.algebra → ℕ := fun n =>
      if hn : n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes then K n hn else 0
    let N : ℕ := ∑ n ∈ hfin.toFinset, F n
    have hKN : ∀ n (hn : n ∈ (st.phaseOneSigmaIdeal I io₀ ep₀).minimalPrimes), K n hn ≤ N := by
      intro n hn
      have h1 := Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset hfin).2 hn)
      have h2 : F n = K n hn := dif_pos hn
      rw [h2] at h1
      exact h1
    have hC : g' ^ N * x ∈ st.phaseOneCentreIdeal I io₀ ep₀ a := by
      rw [hmem]
      intro n _ hn
      have h1 := hK n hn
      rw [Ideal.mem_comap] at h1
      rw [← Nat.sub_add_cancel (hKN n hn), pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ h1
    have h3 := Ideal.mem_map_of_mem φ hC
    rw [map_mul, ← hxm, map_pow] at h3
    have h4 : φ g' ^ (N + m) * x' ∈ (st.phaseOneCentreIdeal I io₀ ep₀ a).map φ := by
      convert h3 using 1
      ring
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit.pow _)).1 h4
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, hmem']
    rw [hmem] at hx
    intro n' hn'p hn'
    have hnmin := hA n' hn'
    have hnpt : st.IsPoint (n'.comap φ) := (hmin hnmin).2.1
    exact ((centreIdealLocalisation_transfer I ρ φ hφ hρk g hloc (n'.comap φ) inferInstance n' hn'p
      rfl (h.eft _ hnpt)).2.1 a ha ha' x).2 (hx _ hnmin)

end Local

open AlgebraicGeometry CategoryTheory

theorem centreIdealLocalisation_basicOpen {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (st : Stage X) (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin st.r → ℝ)
    (hset : ∀ V : X.affineOpens,
      letI : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
      PhaseOneSetting I (st.affine V) io₀)
    (U : X.affineOpens) (g : Γ(X, U))
    (φ : (st.affine U).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine U).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, U) st.r).coeff l))
    (hloc : letI := φ.toAlgebra
      IsLocalization.Away (algebraMap Γ(X, U) (st.affine U).algebra g)
        (st.affine (X.affineBasicOpen g)).algebra)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    letI : Algebra k Γ(X, X.affineBasicOpen g) := (baseRingHom f (X.affineBasicOpen g)).toAlgebra
    (st.affine (X.affineBasicOpen g)).phaseOneCentreIdeal I io₀ ep₀ a =
      ((st.affine U).phaseOneCentreIdeal I io₀ ep₀ a).map φ := by
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, X.affineBasicOpen g) := (baseRingHom f (X.affineBasicOpen g)).toAlgebra
  have hρk : ∀ c : k, (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
      (algebraMap k Γ(X, U) c) = algebraMap k Γ(X, X.affineBasicOpen g) c := by
    intro c
    show (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (baseRingHom f U c) =
      baseRingHom f (X.affineBasicOpen g) c
    simp only [baseRingHom, RingHom.comp_apply]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  exact centreIdealLocalisation_map_eq I _ φ hφ hρk g hloc rfl io₀ ep₀ (hset U) (hset _) a ha ha'

end LargeCharacteristic

end
