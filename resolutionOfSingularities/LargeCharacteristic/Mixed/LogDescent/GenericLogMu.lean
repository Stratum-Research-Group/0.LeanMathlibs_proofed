import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogDescent.GenericLogSpread
import LargeCharacteristic.Mixed.LogDescent.GenericLogBaseChange
import LargeCharacteristic.Mixed.LogGerm.StratumInv

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Kernel

variable {D : Type*} [CommRing D] {s m a : ℕ}

private theorem logGenMu_laurent_eq (v : D) (k : ℕ) :
    algebraMap D (Laurent D 1) v = Laurent.tau 0 ^ k * Laurent.monomial (fun _ => -(k : ℤ)) v := by
  rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, one_mul]
  have : (k • (Pi.single (0 : Fin 1) (1 : ℤ)) + fun _ => -(k : ℤ)) = 0 := by
    funext i
    fin_cases i
    simp
  rw [this]
  rfl

private theorem logGenMu_gr_eq_zero (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (v : D) (k : ℕ) (hk : 1 ≤ k)
    (hv : Laurent.monomial (fun _ => -(k : ℤ)) v ∈ logVertexAlgebra x Y e N nY nE) :
    algebraMap D (logGr x Y e N nY nE) v = 0 := by
  have h1 : algebraMap D (logVertexAlgebra x Y e N nY nE) v =
      logVertexT x Y e N nY nE ^ k * ⟨_, hv⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_algebraMap, SubmonoidClass.coe_pow, Subalgebra.coe_mul]
    rw [logGenMu_laurent_eq v k]
    rfl
  rw [IsScalarTower.algebraMap_apply D (logVertexAlgebra x Y e N nY nE) (logGr x Y e N nY nE), h1,
    Ideal.Quotient.algebraMap_eq, map_mul, map_pow]
  have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexT x Y e N nY nE) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [hT, zero_pow (by omega), zero_mul]

private theorem logGenMu_span_le_logConeKer (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (hN : 1 ≤ N) (hnY : ∀ j, 1 ≤ nY j) (hnE : ∀ j, 1 ≤ nE j) :
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e) ≤ logConeKer x Y e N nY nE := by
  rw [Ideal.span_le]
  rintro v ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact logGenMu_gr_eq_zero x Y e N nY nE _ N hN (logVertexX x Y e N nY nE i).2
  · exact logGenMu_gr_eq_zero x Y e N nY nE _ (nY j) (hnY j) (logVertexY x Y e N nY nE j).2
  · exact logGenMu_gr_eq_zero x Y e N nY nE _ (nE j) (hnE j) (logVertexE x Y e N nY nE j).2

end Kernel

section AtZ

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

private theorem logGenMu_coneAt {B : Type u} [CommRing B] {ι : Type} [Fintype ι] (e : ι → B)
    (p : Ideal B) [p.IsPrime] {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1) (ε : ι → ℚ) (N : ℕ) (hN : 0 < N) (nY : Fin a → ℕ)
    (hnY : ∀ j, (nY j : ℚ) = N * w j) (nE : ι → ℕ) (hnE : ∀ j, 0 < nE j ∧ (N : ℚ) * ε j ≤ nE j)
    (z : Ideal B) [z.IsPrime] [IsNoetherianRing (Localization.AtPrime z)] (hpz : p ≤ z)
    (hzL : LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)))
    (heqz : ∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
        (fun j => algebraMap B (Localization.AtPrime z) (e j)) ε (l : ℝ)) ∧
      algebraMap B (Localization.AtPrime z) (x' i) ^ n +
        ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0)
    (hcz : logGenSpread_centreAt z x' Y' e = p.map (algebraMap B (Localization.AtPrime z)))
    (hcht : (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞))
    (hcreg : IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e)) :
    ∃ (fz : ℕ) (uz : Fin fz → Localization.AtPrime z),
      IsLogConeData (e := logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j))
        p₀ (d + 2) (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (x' i)))
        (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (Y' j)))
        (fun k => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (uz k)) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) := by
  classical
  have hdom : IsDomain (Localization.AtPrime z) := hzL.isDomain
  have hcat : IsCatenaryRing (Localization.AtPrime z) := hzL.excellent.2.2.2 (Localization.AtPrime z)
  set S : Set (Localization.AtPrime z) := Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
    Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪
    Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j)) with hSdef
  have hSc : Ideal.span S = logGenSpread_centreAt z x' Y' e := (logGenSpread_centreAt_eq_span z x' Y' e).symm
  have hdisj : Disjoint (z.primeCompl : Set B) (p : Set B) :=
    Set.disjoint_left.2 fun b hb hbp => hb (hpz hbp)
  have hSp : (Ideal.span S).IsPrime := by
    rw [hSc, hcz]; exact IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl _ p inferInstance hdisj
  have hSr : IsRegularLocalRing (Localization.AtPrime z ⧸ Ideal.span S) := by rw [hSc]; exact hcreg
  obtain ⟨fz, uz, hgenz, hdimz⟩ := logGenSpread_params hcat S
  have hm_z : Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪ Set.range uz ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j))) = maximalIdeal (Localization.AtPrime z) := by
    rw [← hgenz, hSdef]
    congr 1
    ext v
    simp only [Set.mem_union]
    tauto
  have hdim_z : ringKrullDim (Localization.AtPrime z) = ((a + fz + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
    rw [hdimz, hSc, hcht]
    have : a + fz + Fintype.card ι = (a + Fintype.card ι) + fz := by omega
    rw [this]
    rfl
  have hcone := logGenSpread_isLogConeData hzL (fun i => algebraMap B (Localization.AtPrime z) (x' i))
    (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) uz w ε hm_z hdim_z hw heqz N hN nY hnY nE hnE
  exact ⟨fz, uz, hcone⟩

include hg in

private theorem logGenMu_inv_at {B : Type u} [CommRing B] (hB : IsExcellentRing B) {ι : Type} [Fintype ι] (e : ι → B)
    (p : Ideal B) [p.IsPrime] {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1) (ε : ι → ℚ) (N : ℕ) (hN : 0 < N) (nY : Fin a → ℕ)
    (hnY : ∀ j, (nY j : ℚ) = N * w j) (nE : ι → ℕ) (hnE : ∀ j, 0 < nE j ∧ (N : ℚ) * ε j ≤ nE j)
    (z : Ideal B) [z.IsPrime] (hpz : p ≤ z)
    (hzL : LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)))
    (heqz : ∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
        (fun j => algebraMap B (Localization.AtPrime z) (e j)) ε (l : ℝ)) ∧
      algebraMap B (Localization.AtPrime z) (x' i) ^ n +
        ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0)
    (hcz : logGenSpread_centreAt z x' Y' e = p.map (algebraMap B (Localization.AtPrime z)))
    (hcht : (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞))
    (hcreg : IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e)) :
    (ofLex (logOVal gau (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j))).1 ≤
      ENNReal.ofReal (gau.psi fun j => (w j : ℝ)) := by
  classical
  have hOn : IsNoetherianRing (Localization.AtPrime z) := IsLocalization.isNoetherianRing z.primeCompl _ hB.1
  obtain ⟨fz, uz, hcone⟩ := logGenMu_coneAt e p x' Y' w hw ε N hN nY hnY nE hnE z hpz hzL heqz hcz hcht hcreg
  obtain ⟨hD, hchar⟩ := logLocal_completion_isLogGerm hzL
  have hDn : IsNoetherianRing (logCompletion (Localization.AtPrime z)) := hD.isNoetherianRing
  set φ := algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) with hφ
  set e' := logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j) with he'
  have hrange : Set.range e' = Set.range fun j => φ (algebraMap B (Localization.AtPrime z) (e j)) := by
    show Set.range ((fun j => φ (algebraMap B (Localization.AtPrime z) (e j))) ∘ (Fintype.equivFin ι).symm) = _
    exact (Fintype.equivFin ι).symm.surjective.range_comp _
  set I := (Ideal.span (Set.range e')).radical with hIdef
  have hIm : I ≤ maximalIdeal (logCompletion (Localization.AtPrime z)) := by
    rw [hIdef, (IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact hD.mem_maximalIdeal k
  have hnt : Nontrivial (logStratum (logCompletion (Localization.AtPrime z)) e') :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hIm)
  have hred : IsReduced (logCompletion (Localization.AtPrime z) ⧸ I) :=
    (Ideal.isRadical_iff_quotient_reduced I).1 (Ideal.radical_isRadical _)
  have hgood : gau.Good (ringChar (ResidueField (logCompletion (Localization.AtPrime z)))) := by
    rw [hchar]; exact hg _ hzL.le_residueChar
  rw [logOVal_eq_logVal]
  show logInv1 _ _ gau ≤ _
  refine logStratum_inv_le_psi gau hgood hD (u := fun k => φ (uz k)) hcone.preLift.1 hcone.preLift.2.1 hw
    fun i => ?_
  obtain ⟨n, c, hn, hc, heq⟩ := heqz i
  refine logGenSpread_mem_level_quot I (fun j => φ (algebraMap B (Localization.AtPrime z) (Y' j))) w
    (fun j => φ (algebraMap B (Localization.AtPrime z) (e j))) ε
    (fun j => Ideal.le_radical (Ideal.subset_span (hrange ▸ ⟨j, rfl⟩))) (fun j => (hw j).1.le) _ n
    (fun l => φ (c l)) hn (fun l => ?_) ?_
  · rw [← logGenSpread_monomial_map]; exact Ideal.mem_map_of_mem _ (hc l)
  · have h2 := congrArg φ heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h2
    exact h2

end AtZ

section MuAt

variable {d p₀ : ℕ}

private theorem logGenMu_mu_at {B : Type u} [CommRing B] (hB : IsExcellentRing B) {ι : Type} [Fintype ι] (e : ι → B)
    (p : Ideal B) [p.IsPrime] (g : B) (hgp : g ∉ p) {m a : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (hAway : (Ideal.span (Set.range x' ∪ Set.range Y' ∪ Set.range e)).map (algebraMap B (Localization.Away g)) =
      p.map (algebraMap B (Localization.Away g)))
    (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1) (ε : ι → ℚ) (N : ℕ) (hN : 0 < N) (nY : Fin a → ℕ)
    (hnY : ∀ j, (nY j : ℚ) = N * w j) (nE : ι → ℕ) (hnE : ∀ j, 0 < nE j ∧ (N : ℚ) * ε j ≤ nE j)
    (z : Ideal B) [z.IsPrime] (hgz : g ∉ z) (hpz : p ≤ z)
    (hzL : LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)))
    (heqz : ∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
      (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
        (fun j => algebraMap B (Localization.AtPrime z) (e j)) ε (l : ℝ)) ∧
      algebraMap B (Localization.AtPrime z) (x' i) ^ n +
        ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0)
    (hcz : logGenSpread_centreAt z x' Y' e = p.map (algebraMap B (Localization.AtPrime z)))
    (hcht : (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞))
    (hcreg : IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e)) :
    logOMu (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)) =
      (letI := (logConeMap (fun i => algebraMap B (Localization.Away g) (x' i))
          (fun j => algebraMap B (Localization.Away g) (Y' j))
          (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
          (fun k => nE ((Fintype.equivFin ι).symm k))).toModule;
        genericRank (MvPolynomial (LogConeVar a (fun k => nE ((Fintype.equivFin ι).symm k)))
          (logConeBase (fun i => algebraMap B (Localization.Away g) (x' i))
            (fun j => algebraMap B (Localization.Away g) (Y' j))
            (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
            (fun k => nE ((Fintype.equivFin ι).symm k))))
          (logGr (fun i => algebraMap B (Localization.Away g) (x' i))
            (fun j => algebraMap B (Localization.Away g) (Y' j))
            (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
            (fun k => nE ((Fintype.equivFin ι).symm k)))) := by
  classical
  have hBn : IsNoetherianRing B := hB.1
  have hOn : IsNoetherianRing (Localization.AtPrime z) := IsLocalization.isNoetherianRing z.primeCompl _ hB.1
  obtain ⟨fz, uz, hcone⟩ := logGenMu_coneAt e p x' Y' w hw ε N hN nY hnY nE hnE z hpz hzL heqz hcz hcht hcreg
  obtain ⟨hkp, -⟩ := logConeBase_equiv hcone
  have hkp' : (RingHom.ker (algebraMap (logCompletion (Localization.AtPrime z))
      (logGr (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (x' i)))
        (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (Y' j)))
        (logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j)) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k))))).IsPrime := hkp
  have hdomz : IsDomain (logConeBase
      (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (x' i)))
      (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (Y' j)))
      (logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j)) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) := Ideal.Quotient.isDomain _
  rw [logOMu_eq_logMu, ← logCone_rank hcone]

  have hle : Submonoid.powers g ≤ z.primeCompl := by
    rintro _ ⟨n, rfl⟩
    exact fun h => hgz ((inferInstance : z.IsPrime).mem_of_pow_mem n h)
  let alg1 : Algebra (Localization.Away g) (Localization.AtPrime z) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers g) z.primeCompl hle
  have tower1 : IsScalarTower B (Localization.Away g) (Localization.AtPrime z) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ hle
  have loc1 : IsLocalization ((z.primeCompl).map (algebraMap B (Localization.Away g)))
      (Localization.AtPrime z) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ _ hle
  have flat1 : Module.Flat (Localization.Away g) (Localization.AtPrime z) :=
    IsLocalization.flat _ ((z.primeCompl).map (algebraMap B (Localization.Away g)))
  have tower2 : IsScalarTower (Localization.Away g) (Localization.AtPrime z)
      (logCompletion (Localization.AtPrime z)) := inferInstance
  have flat2 : Module.Flat (Localization.Away g) (logCompletion (Localization.AtPrime z)) :=
    Module.Flat.trans _ (Localization.AtPrime z) _
  have hcomp : ∀ b : B, algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.Away g) b) =
        algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b) := by
    intro b
    rw [IsScalarTower.algebraMap_apply (Localization.Away g) (Localization.AtPrime z)
      (logCompletion (Localization.AtPrime z)), ← IsScalarTower.algebraMap_apply B (Localization.Away g)
      (Localization.AtPrime z)]
  have hx : (fun i => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.Away g) (x' i))) =
      fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (x' i)) := funext fun i => hcomp _
  have hY : (fun j => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.Away g) (Y' j))) =
      fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (Y' j)) := funext fun j => hcomp _
  have he : (fun k => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
      (algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k)))) =
      logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)) :=
    funext fun k => hcomp _

  have hgpow : Disjoint ((Submonoid.powers g : Submonoid B) : Set B) (p : Set B) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨n, rfl⟩ hn
    exact hgp ((inferInstance : p.IsPrime).mem_of_pow_mem n hn)
  have hP₁ : (p.map (algebraMap B (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ p inferInstance hgpow
  have hrange₁ : Set.range (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) =
      Set.range (fun j => algebraMap B (Localization.Away g) (e j)) :=
    (Fintype.equivFin ι).symm.surjective.range_comp (fun j => algebraMap B (Localization.Away g) (e j))
  have hspan₁ : Ideal.span (Set.range (fun i => algebraMap B (Localization.Away g) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.Away g) (Y' j)) ∪
      Set.range (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k)))) =
      p.map (algebraMap B (Localization.Away g)) := by
    rw [← hAway, Ideal.map_span, hrange₁, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  have hker1_ge : p.map (algebraMap B (Localization.Away g)) ≤
      logConeKer (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) := by
    rw [← hspan₁]
    refine logGenMu_span_le_logConeKer _ _ _ N nY _ hN (fun j => ?_) (fun k => (hnE _).1)
    have h1 : (0 : ℚ) < nY j := by rw [hnY j]; exact mul_pos (by exact_mod_cast hN) (hw j).1
    exact_mod_cast h1

  have hkz : logConeKer
      (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (x' i)))
      (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (Y' j)))
      (logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j)) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k)) =
      (p.map (algebraMap B (Localization.AtPrime z))).map
        (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))) := by
    rw [logConeKer_eq hcone, ← hcz, logGenSpread_centreAt_eq_span, Ideal.map_span]
    congr 1
    ext v
    simp only [Set.mem_union, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, -, rfl⟩)
      · exact ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
      · exact ⟨_, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
      · exact ⟨_, Or.inr ⟨(Fintype.equivFin ι).symm k, rfl⟩, rfl⟩
    · rintro ⟨_, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), rfl⟩
      · exact Or.inl (Or.inl ⟨i, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
      · refine Or.inr ⟨Fintype.equivFin ι j, (hnE _).1, ?_⟩
        show _ = algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j))))
        rw [Equiv.symm_apply_apply]
  have hdisj₂ : Disjoint (((z.primeCompl).map (algebraMap B (Localization.Away g)) : Submonoid _) :
      Set (Localization.Away g)) (p.map (algebraMap B (Localization.Away g)) : Set (Localization.Away g)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨b, hb, rfl⟩ hbp
    have : b ∈ (p.map (algebraMap B (Localization.Away g))).comap (algebraMap B (Localization.Away g)) := hbp
    exact hb (hpz ((IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g)
      (I := p) inferInstance hgpow).le this))
  have hcomap : (logConeKer
      (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (x' i)))
      (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) (Y' j)))
      (logOFamily (Localization.AtPrime z) fun j => algebraMap B (Localization.AtPrime z) (e j)) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))).comap
        (algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))) =
      p.map (algebraMap B (Localization.Away g)) := by
    rw [hkz, IsScalarTower.algebraMap_eq (Localization.Away g) (Localization.AtPrime z)
      (logCompletion (Localization.AtPrime z)), ← Ideal.comap_comap]
    have : Module.FaithfullyFlat (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat]
    have hmap : p.map (algebraMap B (Localization.AtPrime z)) =
        (p.map (algebraMap B (Localization.Away g))).map (algebraMap (Localization.Away g) (Localization.AtPrime z)) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hmap]
    exact IsLocalization.under_map_of_isPrime_disjoint _ (Localization.AtPrime z) hP₁ hdisj₂
  have hker1_le : logConeKer (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) ≤
      (logConeKer (fun i => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (x' i)))
        (fun j => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (Y' j)))
        (fun k => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k)))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k))).comap
          (algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))) := by
    obtain ⟨Φ, -, -⟩ := logGr_baseChange (D₂ := logCompletion (Localization.AtPrime z))
      (fun i => algebraMap B (Localization.Away g) (x' i)) (fun j => algebraMap B (Localization.Away g) (Y' j))
      (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))
    intro b hb
    rw [Ideal.mem_comap]
    show _ ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have hb' := (RingHom.mem_ker (f := algebraMap (Localization.Away g)
      (logGr (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k))))).1 hb
    have h1 : algebraMap (logCompletion (Localization.AtPrime z)) (TensorProduct (Localization.Away g)
        (logCompletion (Localization.AtPrime z)) (logGr (fun i => algebraMap B (Localization.Away g) (x' i))
          (fun j => algebraMap B (Localization.Away g) (Y' j))
          (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
          (fun k => nE ((Fintype.equivFin ι).symm k))))
        (algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z)) b) = 0 := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_one_eq_one_tmul, hb', TensorProduct.tmul_zero]
    have h2 := congrArg Φ h1
    rwa [AlgEquiv.commutes, map_zero] at h2
  have hker₁ : logConeKer (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) = p.map (algebraMap B (Localization.Away g)) := by
    refine le_antisymm ?_ hker1_ge
    refine hker1_le.trans ?_
    rw [hx, hY, he, hcomap]
  have hker : (logConeKer (fun i => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (x' i)))
        (fun j => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (Y' j)))
        (fun k => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
          (algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k)))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k))).comap
          (algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))) =
      logConeKer (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k)) := by
    rw [hker₁, hx, hY, he, hcomap]
  have hk₁p : (RingHom.ker (algebraMap (Localization.Away g)
      (logGr (fun i => algebraMap B (Localization.Away g) (x' i))
        (fun j => algebraMap B (Localization.Away g) (Y' j))
        (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
        (fun k => nE ((Fintype.equivFin ι).symm k))))).IsPrime := by
    show (logConeKer _ _ _ N nY _).IsPrime
    rw [hker₁]; exact hP₁
  have hdom₁ : IsDomain (logConeBase (fun i => algebraMap B (Localization.Away g) (x' i))
      (fun j => algebraMap B (Localization.Away g) (Y' j))
      (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) := Ideal.Quotient.isDomain _
  have hdom₂ : IsDomain (logConeBase
      (fun i => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
        (algebraMap B (Localization.Away g) (x' i)))
      (fun j => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
        (algebraMap B (Localization.Away g) (Y' j)))
      (fun k => algebraMap (Localization.Away g) (logCompletion (Localization.AtPrime z))
        (algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k)))) N nY
      (fun k => nE ((Fintype.equivFin ι).symm k))) := by
    rw [hx, hY, he]; exact hdomz
  have hrank := logGr_genericRank_baseChange (D₂ := logCompletion (Localization.AtPrime z))
    (fun i => algebraMap B (Localization.Away g) (x' i)) (fun j => algebraMap B (Localization.Away g) (Y' j))
    (fun k => algebraMap B (Localization.Away g) (e ((Fintype.equivFin ι).symm k))) N nY
    (fun k => nE ((Fintype.equivFin ι).symm k)) hker
  rw [hx, hY, he] at hrank
  rw [← hrank]

end MuAt

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

theorem logGen_mu_eq_inv1_le (hlift : LogOLiftProp.{u} gau p₀) : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι]
    (e : ι → B) (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          logOMu (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) =
              logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
            (ofLex (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))).1 ≤
              (ofLex (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))).1 := by
  intro B _ hB ι _ e q _ _ hq hμε
  obtain ⟨hμ, hε⟩ := hμε
  have hBn : IsNoetherianRing B := hB.1
  have hOq : IsNoetherianRing (Localization.AtPrime q) := IsLocalization.isNoetherianRing q.primeCompl _ hB.1
  have hdomq : IsDomain (Localization.AtPrime q) := hq.isDomain
  have hcatq : IsCatenaryRing (Localization.AtPrime q) := hq.excellent.2.2.2 (Localization.AtPrime q)
  obtain ⟨m, a, f, x, Y, u, w, hL, -⟩ := hlift (Localization.AtPrime q) _ hq hμ hε
  obtain ⟨hw, hm, hdim, -, -, heqn⟩ := id hL
  obtain ⟨g, x', Y', p, hp, hpq, hgq, -, -, hAway, hz⟩ :=
    logGenSpread_spread_prime hB e q hcatq x Y u w (logOWeights gau (Localization.AtPrime q) _) hm hdim heqn
  obtain ⟨N, hN, nY, hnY⟩ := logGenSpread_common_den w (fun j => (hw j).1.le)
  have hnE : ∀ j, 0 < ⌈(N : ℚ) * logOWeights gau (Localization.AtPrime q)
      (fun j => algebraMap B (Localization.AtPrime q) (e j)) j⌉₊ + 1 ∧
      (N : ℚ) * logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B (Localization.AtPrime q) (e j)) j ≤
        ((⌈(N : ℚ) * logOWeights gau (Localization.AtPrime q)
          (fun j => algebraMap B (Localization.AtPrime q) (e j)) j⌉₊ + 1 : ℕ) : ℚ) := fun j =>
    ⟨Nat.succ_pos _, (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)⟩
  have hgp : g ∉ p := fun h => hgq (hpq h)
  refine ⟨g, hgq, fun z _ hqz hgz hzL => ⟨?_, ?_⟩⟩
  · obtain ⟨heqz, hcz, -, hcht, hcreg⟩ := hz z hqz hgz
    obtain ⟨heqq, hcq, -, hchtq, hcregq⟩ := hz q le_rfl hgq
    rw [logGenMu_mu_at hB e p g hgp x' Y' hAway w hw _ N hN nY hnY _ hnE z hgz (hpq.trans hqz) hzL heqz hcz hcht
      hcreg, logGenMu_mu_at hB e p g hgp x' Y' hAway w hw _ N hN nY hnY _ hnE q hgq hpq hq heqq hcq hchtq hcregq]
  · obtain ⟨heqz, hcz, -, hcht, hcreg⟩ := hz z hqz hgz
    refine (logGenMu_inv_at gau hg hB e p x' Y' w hw _ N hN nY hnY _ hnE z (hpq.trans hqz) hzL heqz hcz hcht
      hcreg).trans ?_
    have hlq := (logLift_of_isLogLift gau hg _ hq hμ hε x Y u w hL).1
    rw [logOVal_eq_logVal]
    exact hlq.2.2.2.1.le

end LargeCharacteristic.Mixed

end
