import LargeCharacteristic.Stage.PhaseOneParity
import LargeCharacteristic.Stage.LevelPolynomial
import LargeCharacteristic.Stage.LocalisationCriterion

noncomputable section

universe u

open scoped ENNReal
open Polynomial

namespace LargeCharacteristic

attribute [local instance] Polynomial.algebra

theorem localization_map_C_mem_iff {O : Type*} [CommRing O] [IsLocalRing O] (J : Ideal O) (y : O) :
    algebraMap O (Localization.AtPrime ((IsLocalRing.maximalIdeal O).map (C : O →+* O[X]))) y ∈
      J.map (algebraMap O (Localization.AtPrime ((IsLocalRing.maximalIdeal O).map (C : O →+* O[X])))) ↔
      y ∈ J := by
  set P := (IsLocalRing.maximalIdeal O).map (C : O →+* O[X]) with hP
  constructor
  · intro h
    rw [IsScalarTower.algebraMap_apply O O[X] (Localization.AtPrime P),
      IsScalarTower.algebraMap_eq O O[X] (Localization.AtPrime P), ← Ideal.map_map] at h
    obtain ⟨g, hg, hgy⟩ := localization_exists_mul_mem P _ h
    simp only [Polynomial.algebraMap_eq] at hgy
    have hg' : ∃ n, g.coeff n ∉ IsLocalRing.maximalIdeal O := by
      by_contra hc
      push Not at hc
      exact hg (Ideal.mem_map_C_iff.2 hc)
    obtain ⟨n, hn⟩ := hg'
    rw [Ideal.mem_map_C_iff] at hgy
    have := hgy n
    rw [Polynomial.coeff_mul_C] at this
    have hu : IsUnit (g.coeff n) := (IsLocalRing.mem_maximalIdeal _).not.1 hn |> not_not.1
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at this
    have := J.mul_mem_left (↑u⁻¹ : O) this
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  · exact Ideal.mem_map_of_mem _

theorem eftLocal_localization_map_C {k : Type u} [Field k] {d : ℕ} {O : Type u} [CommRing O]
    [Algebra k O] [IsLocalRing O] [IsNoetherianRing O] (hO : EFTLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) :
    EFTLocal k d (Localization.AtPrime ((IsLocalRing.maximalIdeal O).map (C : O →+* O[X]))) where
  isLocalRing := inferInstance
  isDomain := by
    have := hO.isDomain
    exact IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  essFiniteType := by
    have := hO.essFiniteType
    have : Algebra.EssFiniteType k O[X] := Algebra.EssFiniteType.comp k O O[X]
    infer_instance
  dim_le := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height ((IsLocalRing.maximalIdeal O).map (C : O →+* O[X]))
      (Localization.AtPrime ((IsLocalRing.maximalIdeal O).map (C : O →+* O[X]))),
      Polynomial.height_map_C, IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact hdim.trans (by exact_mod_cast Nat.le_succ d)
  infinite_field := by
    obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨algebraMap O _ s, fun g hg => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs g hg).map _

theorem mem_map_algEquiv_symm_iff {k A B : Type*} [CommSemiring k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (J : Ideal B) (z : A) :
    z ∈ J.map e.symm ↔ e z ∈ J := by
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨e z, h, by simp⟩

theorem StageInvariant.mem_ideal_iff_of_algEquiv {k : Type u} [Field k] {d : ℕ}
    (I : StageInvariant k d) {O O' : Type u} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
    (φ : O ≃ₐ[k] O') (hO : EFTLocal k d O) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (z : O') :
    z ∈ I.ideal O' a ↔ φ.symm z ∈ I.ideal O a := by
  rw [(I.map_algEquiv O O' φ hO).2.2.1 a ha ha', Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨φ.symm z, h, by simp⟩

theorem AffineStage.epAt_eq_sSup_of_iff {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
    {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r) (q : Ideal st.algebra)
    (hq : q.IsPrime) (j : Fin r) (S : ℝ → Prop)
    (hS : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        I.ideal (Localization.AtPrime q) a ↔ S a)) :
    st.epAt I q hq j = sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧ S a} := by
  unfold AffineStage.epAt
  congr 1
  ext a
  constructor
  · rintro ⟨ha, ha', h⟩
    exact ⟨ha, ha', (hS a ha ha').1 h⟩
  · rintro ⟨ha, ha', h⟩
    exact ⟨ha, ha', (hS a ha ha').2 h⟩

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

set_option maxHeartbeats 1000000 in

theorem phaseOne_successor_of_T_notMem_of (hR : IsNoetherianRing R) (hS1 : st.S1)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      EFTLocal k d (Localization.AtPrime q))
    (hdim : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞))
    {N : ℕ} {e : Fin r → ℕ} (hN0 : 0 < N)
    (hhom : ∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N)))
    (hmapc : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (q ∈ st.phaseOneSigma I io₀ ep₀ →
        (st.phaseOneCentreIdeal I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          I.ideal (Localization.AtPrime q) a) ∧
      (q ∉ st.phaseOneSigma I io₀ ep₀ →
        (st.phaseOneCentreIdeal I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          ⊤))
    (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st
      (fun i : ℤ => generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N)) e st')
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [hq' : q'.IsPrime] (hpt : st'.IsPoint q')
    (hT : st'.tauElem (Fin.last r) ∉ q') :
    ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ q ∉ st.phaseOneSigma I io₀ ep₀ ∧
      st'.ioAt I q' hq' = st.ioAt I q hq ∧ st'.epAt I q' hq' = Fin.snoc (st.epAt I q hq) 0 := by
  classical
  set Cf := st.phaseOneCentreIdeal I io₀ ep₀ with hCf
  set FF : ℤ → Ideal st.algebra := fun i => generatedFiltration Cf ((i : ℝ) / N) with hFF
  have h0 : FF 0 = ⊤ := generatedFiltration_eq_top _ (by simp)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set q := q'.comap (levelBase hst' hhom h0) with hq_def
  have hqpt : st.IsPoint q := levelBase_comap_isPoint hst' hhom h0 hgood q' hpt
  haveI hqp : q.IsPrime := hqpt.1

  have hnotS : q ∉ st.phaseOneSigma I io₀ ep₀ := by
    intro hqS
    have hCq : ∀ b, 0 < b → b ≤ 1 → Cf b ≤ q := by
      intro b hb hb1 x hx
      have h1 := (hmapc q hqpt hb hb1).1 hqS
      have h2 : algebraMap st.algebra (Localization.AtPrime q) x ∈ IsLocalRing.maximalIdeal _ :=
        I.ideal_le_maximalIdeal _ (heft q hqpt) hb hb1 (h1 ▸ Ideal.mem_map_of_mem _ hx)
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 h2
    obtain ⟨i, x, hx, hi, -, hxq⟩ := levelSucc_exists_pos_level hst' hhom hgood q' hpt.2.2
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    have hFq : FF n ≤ q := generatedFiltration_le_of_forall Cf q hCq (by
      have : (1 : ℝ) ≤ (n : ℤ) := by exact_mod_cast hi
      positivity)
    exact hxq ((levelBase_mem_iff_of_tau_notMem hst' hhom h0 hT n x hx).1 (hFq hx))

  have : IsNoetherianRing st.algebra := isNoetherianRing_of_fg hS1
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  set ψ := levelPoly hst' hhom h0 with hψ
  have hψX : ψ X = st'.tauElem (Fin.last r) := levelPoly_X hst' hhom h0
  letI : Algebra (Polynomial st.algebra) (Localization.AtPrime q') :=
    ((algebraMap st'.algebra (Localization.AtPrime q')).comp ψ).toAlgebra
  have hloc1 : IsLocalization.AtPrime (Localization.AtPrime q') (q'.comap ψ) :=
    isLocalization_atPrime_of_pow_mul ψ (levelPoly_injective hst' hhom h0) q' X
      (by rw [hψX]; exact hT) (fun x => by
        obtain ⟨K, f, hf⟩ := levelPoly_exists_mul hst' hhom h0 x
        exact ⟨K, f, by rw [hψX]; exact hf⟩)
  have hQ : q'.comap ψ = q.map C := levelPoly_comap_eq hst' hhom h0 hpt.2.1 hT
  obtain ⟨P, hP⟩ : ∃ P : Ideal (Polynomial (Localization.AtPrime q)),
      P = (IsLocalRing.maximalIdeal (Localization.AtPrime q)).map
        (C : Localization.AtPrime q →+* Polynomial (Localization.AtPrime q)) := ⟨_, rfl⟩
  haveI hPp : P.IsPrime := by rw [hP]; infer_instance
  have hloc2 : IsLocalization.AtPrime (Localization.AtPrime P) (q.map (C : st.algebra →+* _)) := by
    subst hP
    exact polynomial_isLocalization_atPrime_map_C q
  have hloc1' : IsLocalization.AtPrime (Localization.AtPrime q') (q.map (C : st.algebra →+* _)) := by
    unfold IsLocalization.AtPrime at hloc1 ⊢
    have e : (q.map (C : st.algebra →+* Polynomial st.algebra)).primeCompl = (q'.comap ψ).primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQ]
    rw [e]
    exact hloc1
  obtain ⟨e₀⟩ : Nonempty (Localization.AtPrime q' ≃ₐ[Polynomial st.algebra] Localization.AtPrime P) :=
    ⟨IsLocalization.algEquiv (q.map (C : st.algebra →+* _)).primeCompl _ _⟩
  have he₀ : ∀ f : Polynomial st.algebra,
      e₀ (algebraMap st'.algebra (Localization.AtPrime q') (ψ f)) =
        algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P)
          (f.map (algebraMap st.algebra (Localization.AtPrime q))) := by
    intro f
    have := e₀.commutes f
    rw [IsScalarTower.algebraMap_apply (Polynomial st.algebra) (Polynomial (Localization.AtPrime q))
      (Localization.AtPrime P), Polynomial.algebraMap_def, Polynomial.coe_mapRingHom] at this
    exact this
  have hlevk : ∀ c : k, levelBase hst' hhom h0 (algebraMap k st.algebra c) = algebraMap k st'.algebra c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k R st.algebra, IsScalarTower.algebraMap_apply k R st'.algebra,
      AlgHom.commutes]
  obtain ⟨φk, he_eq⟩ : ∃ φk : Localization.AtPrime q' ≃ₐ[k] Localization.AtPrime P, ∀ z, φk z = e₀ z :=
    ⟨AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) (fun c => by
      change e₀ _ = _
      have h1 : algebraMap k (Localization.AtPrime q') c = algebraMap st'.algebra (Localization.AtPrime q')
          (ψ (Polynomial.C (algebraMap k st.algebra c))) := by
        rw [hψ, levelPoly_C, hlevk,
          ← IsScalarTower.algebraMap_apply k st'.algebra (Localization.AtPrime q') c]
      rw [h1, he₀, Polynomial.map_C,
        ← IsScalarTower.algebraMap_apply k st.algebra (Localization.AtPrime q) c,
        ← Polynomial.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply k (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P) c]),
      fun _ => rfl⟩
  have he : ∀ f : Polynomial st.algebra,
      φk (algebraMap st'.algebra (Localization.AtPrime q') (ψ f)) =
        algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P)
          (f.map (algebraMap st.algebra (Localization.AtPrime q))) := fun f => (he_eq _).trans (he₀ f)
  have hEP : EFTLocal k d (Localization.AtPrime P) := by
    subst hP
    exact eftLocal_localization_map_C (heft q hqpt) (hdim q hqpt)
  have hsep := I.sep (Localization.AtPrime q) (heft q hqpt) P hP
  have hmap := I.map_algEquiv (Localization.AtPrime P) (Localization.AtPrime q') φk.symm hEP
  refine ⟨q, hqp, hqpt, hnotS, ?_, ?_⟩
  · change I.io (Localization.AtPrime q') = I.io (Localization.AtPrime q)
    rw [StageInvariant.io, StageInvariant.io, hmap.1, hmap.2.1]
    exact hsep.1
  · have hXnot : algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P) X ∉
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _, hP, Ideal.mem_map_C_iff]
      intro h
      have := h 1
      rw [Polynomial.coeff_X_one] at this
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 this)
    have hTe : φk (algebraMap st'.algebra (Localization.AtPrime q') (st'.tauElem (Fin.last r))) =
        algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P) X := by
      rw [← hψX, he, Polynomial.map_X]
    have hmem : ∀ (a : ℝ), 0 < a → a ≤ 1 → ∀ z, z ∈ I.ideal (Localization.AtPrime q') a ↔
        φk z ∈ I.ideal (Localization.AtPrime P) a := by
      intro a ha ha' z
      have h1 := I.mem_ideal_iff_of_algEquiv φk.symm hEP ha ha' z
      rwa [AlgEquiv.symm_symm] at h1
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, AffineStage.epAt_eq_sSup_of_iff I st' q' hq' (Fin.last r) (fun _ => False)
        (fun a ha ha' => by
          rw [hmem a ha ha', hTe, iff_false]
          exact fun h => hXnot (I.ideal_le_maximalIdeal _ hEP ha ha' h))]
      simp
    | cast j0 =>
      rw [Fin.snoc_castSucc, AffineStage.epAt_eq_sSup_of_iff I st q hqp j0 _ (fun a _ _ => Iff.rfl)]
      refine AffineStage.epAt_eq_sSup_of_iff I st' q' hq' (Fin.castSucc j0) _ (fun a ha ha' => ?_)
      rw [hmem a ha ha', hsep.2 a ha ha']
      have hτ : st.tauElem j0 ∈ FF (e j0) := levelSucc_tau_mem hst' j0
      have hkey : st'.tauElem (Fin.castSucc j0) * st'.tauElem (Fin.last r) ^ (e j0) =
          ψ (Polynomial.C (st.tauElem j0)) := by
        rw [hψ, levelPoly_C, levelBase_eq_levelElem_mul hst' hhom h0 _ (e j0) hτ]
        congr 1
        exact Subtype.ext (levelSucc_tau_castSucc_coe j0)
      have h2 := congrArg (fun z => φk (algebraMap st'.algebra (Localization.AtPrime q') z)) hkey
      simp only [map_mul, map_pow] at h2
      rw [he, Polynomial.map_C, hTe] at h2
      have hu : IsUnit (algebraMap (Polynomial (Localization.AtPrime q)) (Localization.AtPrime P) X ^
          (e j0)) := (IsLocalRing.notMem_maximalIdeal.1 hXnot).pow _
      rw [← Ideal.mul_unit_mem_iff_mem _ hu, h2, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (Localization.AtPrime q) (Polynomial (Localization.AtPrime q))
          (Localization.AtPrime P)]
      subst hP
      exact localization_map_C_mem_iff _ _

theorem phaseOne_comap_mem_sigma_of_tau_mem {N : ℕ} {e : Fin r → ℕ}
    (hhom : ∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N)))
    (hmapc : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (q ∈ st.phaseOneSigma I io₀ ep₀ →
        (st.phaseOneCentreIdeal I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          I.ideal (Localization.AtPrime q) a) ∧
      (q ∉ st.phaseOneSigma I io₀ ep₀ →
        (st.phaseOneCentreIdeal I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          ⊤))
    (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st
      (fun i : ℤ => generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N)) e st')
    (hgood : IsLevelSuccessorGood st e st')
    (q' : Ideal st'.algebra) [q'.IsPrime] (hpt : st'.IsPoint q')
    (hT : st'.tauElem (Fin.last r) ∈ q')
    (h0 : generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (((0 : ℤ) : ℝ) / N) = ⊤) :
    q'.comap (levelBase hst' hhom h0) ∈ st.phaseOneSigma I io₀ ep₀ := by
  set q := q'.comap (levelBase hst' hhom h0)
  have hqpt : st.IsPoint q := levelBase_comap_isPoint hst' hhom h0 hgood q' hpt
  haveI : q.IsPrime := hqpt.1
  by_contra hqS
  have hC1 : ¬ st.phaseOneCentreIdeal I io₀ ep₀ 1 ≤ q := by
    intro hle
    have := Ideal.map_mono (f := algebraMap st.algebra (Localization.AtPrime q)) hle
    rw [(hmapc q hqpt one_pos le_rfl).2 hqS, Localization.AtPrime.map_eq_maximalIdeal] at this
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 this)
  obtain ⟨x, hx, hxq⟩ := Set.not_subset.1
    (generatedFiltration_not_le _ q hC1 ((((1 : ℕ) : ℤ) : ℝ) / N))
  exact hxq (levelBase_mem_of_tau_mem hst' hhom h0 hT 1 le_rfl x hx)

end LargeCharacteristic

end
