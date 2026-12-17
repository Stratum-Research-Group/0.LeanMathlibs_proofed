import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.PhaseOneLevels
import LargeCharacteristic.Stage.StageComponent

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

theorem localization_exists_mul_mem {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime] (J : Ideal A)
    {y : A} (hy : algebraMap A (Localization.AtPrime q) y ∈
      J.map (algebraMap A (Localization.AtPrime q))) :
    ∃ s, s ∉ q ∧ s * y ∈ J := by
  obtain ⟨⟨⟨x, hx⟩, ⟨m, hm⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 hy
  simp only at h
  rw [← map_mul] at h
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).1 h
  simp only at hc'
  refine ⟨c * m, fun h' => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹_› h' with h'' | h''
    exacts [hc h'', hm h'']
  · rw [show c * m * y = c * (y * m) by ring, hc']
    exact Ideal.mul_mem_left _ _ hx

theorem laurent_isHomogeneousOfDegree_one {R : Type*} [CommRing R] {r : ℕ} :
    (1 : Laurent R r).IsHomogeneousOfDegree 0 := by
  rw [AddMonoidAlgebra.one_def]
  exact Laurent.monomial_isHomogeneousOfDegree _ _

theorem laurent_isHomogeneousOfDegree_pow {R : Type*} [CommRing R] {r : ℕ} {x : Laurent R r}
    {l : Fin r → ℤ} (hx : x.IsHomogeneousOfDegree l) (n : ℕ) : (x ^ n).IsHomogeneousOfDegree (n • l) := by
  induction n with
  | zero => simpa using laurent_isHomogeneousOfDegree_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact isHomogeneousOfDegree_mul ih hx

theorem laurent_isHomogeneousOfDegree_prod {R : Type*} [CommRing R] {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Laurent R r) (g : ι → Fin r → ℤ)
    (hf : ∀ t ∈ s, (f t).IsHomogeneousOfDegree (g t)) :
    (∏ t ∈ s, f t).IsHomogeneousOfDegree (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using laurent_isHomogeneousOfDegree_one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact isHomogeneousOfDegree_mul (hf t (Finset.mem_insert_self _ _))
      (ih fun t' ht' => hf t' (Finset.mem_insert_of_mem ht'))

theorem prod_pow_finsuppSingle {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin r → M) (j : Fin r) :
    ∏ j', f j' ^ (Finsupp.single j 1 : Fin r →₀ ℕ) j' = f j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem sum_mul_finsuppSingle {r : ℕ} (f : Fin r → ℝ) (j : Fin r) :
    ∑ j', ((Finsupp.single j 1 : Fin r →₀ ℕ) j' : ℝ) * f j' = f j := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem phaseOne_parity_step (hS5 : st.S5) {N : ℕ} (hN0 : 0 < N) {e : Fin r → ℕ}
    (he : ∀ j, (e j : ℝ) = N * ep₀ j)
    (hhom : ∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N)))
    (hτ : ∀ j, st.tauElem j ∈
      generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (((e j : ℤ) : ℝ) / N))
    (hgen : ∀ (q : Ideal st.algebra) [q.IsPrime], q ∈ st.phaseOneSigma I io₀ ep₀ →
      ∃ (m : ℕ) (z : Fin m → st.algebra) (α : Fin m → ℝ),
        (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
          (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
            ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
          0 ≤ α i ∧ α i ≤ 1 ∧
          (α i = 0 → z i ∈ q) ∧ (0 < α i → z i ∈ st.phaseOneCentreIdeal I io₀ ep₀ (α i))) ∧
        Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
            (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
              {j | st.tauElem j ∈ q}) =
          IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
        Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
            (IsLocalRing.CotangentSpace (Localization.AtPrime q)) =
          m + {j | st.tauElem j ∈ q}.ncard ∧
        ∀ a : ℝ,
          (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) a).map
              (algebraMap st.algebra (Localization.AtPrime q)) =
            Ideal.span {g | ∃ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
              (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
              a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
              g = algebraMap st.algebra (Localization.AtPrime q)
                ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)})
    (hout : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → q ∉ st.phaseOneSigma I io₀ ep₀ →
      (st.phaseOneCentreIdeal I io₀ ep₀ 1).map (algebraMap st.algebra (Localization.AtPrime q)) = ⊤) :
    ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ j, st.tauElem j ∈ q →
      ∀ (i : ℤ) (x : st.algebra) (l : Fin r → ℤ),
        x ∈ generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) ((i : ℝ) / N) →
        (x : Laurent R r).IsHomogeneousOfDegree l → Odd (l j) →
        ∃ s : st.algebra, s ∉ q ∧ s * x ∈ Ideal.span {st.tauElem j} *
          generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (((i - e j : ℤ) : ℝ) / N) := by
  classical
  intro q _ hpt j hτq i x l hx hxl hodd
  set C := st.phaseOneCentreIdeal I io₀ ep₀ with hC
  set FF : ℤ → Ideal st.algebra := fun i => generatedFiltration C ((i : ℝ) / N) with hFF
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hxe : FF i ≤ FF (i - e j) := generatedFiltration_antitoneLevel C
    (div_le_div_of_nonneg_right (by push_cast; linarith [(e j).cast_nonneg (α := ℝ)]) hNr.le)
  set K : Ideal st.algebra := Ideal.span {st.tauElem j} * FF (i - e j) with hK
  set L := algebraMap st.algebra (Localization.AtPrime q)
  have hS5K : ∀ (a : st.algebra) (ρ : Fin r → ℤ), (a : Laurent R r).IsHomogeneousOfDegree ρ →
      Odd (ρ j) → ∀ w ∈ FF (i - e j), L (a * w) ∈ K.map L := by
    intro a ρ ha hρ w hw
    have h1 := hS5 q hpt j hτq ρ a ha hρ
    rw [map_mul, hK, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    exact Ideal.mul_mem_mul h1 (Ideal.mem_map_of_mem _ hw)
  by_cases hqS : q ∈ st.phaseOneSigma I io₀ ep₀
  · obtain ⟨m, z, α, hz, -, -, hfilt⟩ := hgen q hqS
    set Mono : Set st.algebra := {g | ∃ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
      (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
      (i : ℝ) / N ≤ ∑ k, (β k : ℝ) * α k + ∑ j, (γ j : ℝ) * ep₀ j ∧
      g = (∏ k, z k ^ β k) * ∏ j, st.tauElem j ^ γ j} with hMono
    have hxM : L x ∈ (Ideal.span Mono).map L := by
      have := Ideal.mem_map_of_mem L hx
      rw [hfilt] at this
      rw [Ideal.map_span]
      convert this using 2
      ext g
      constructor
      · rintro ⟨y, ⟨β, γ, h1, h2, rfl⟩, rfl⟩
        exact ⟨β, γ, h1, h2, rfl⟩
      · rintro ⟨β, γ, h1, h2, rfl⟩
        exact ⟨_, ⟨β, γ, h1, h2, rfl⟩, rfl⟩
    obtain ⟨s, hs, hsx⟩ := localization_exists_mul_mem q _ hxM
    have hzlev : ∀ k, z k ∈ generatedFiltration C (α k) := by
      intro k
      by_cases hα : α k = 0
      · rw [hα, generatedFiltration_eq_top C le_rfl]
        trivial
      · have hpos : 0 < α k := lt_of_le_of_ne (hz k).2.2.1 (Ne.symm hα)
        exact le_generatedFiltration C hpos (hz k).2.2.2.1 ((hz k).2.2.2.2.2 hpos)
    have hτlev : ∀ j', st.tauElem j' ∈ generatedFiltration C (ep₀ j') := by
      intro j'
      have h1 := hτ j'
      have h2 : (((e j' : ℤ) : ℝ) / N) = ep₀ j' := by
        rw [Int.cast_natCast, he j']
        field_simp
      rwa [h2] at h1
    have hmono_lev : ∀ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
        (∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ j' ∈
          generatedFiltration C (∑ k, (β k : ℝ) * α k + ∑ j', (γ j' : ℝ) * ep₀ j') :=
      fun β γ => generatedFiltration_mul C _ _ (Ideal.mul_mem_mul
        (generatedFiltration_prod_pow_mem C _ _ _ _ fun k _ => hzlev k)
        (generatedFiltration_prod_pow_mem C _ _ _ _ fun j' _ => hτlev j'))
    choose dg hdg using fun k => (hz k).1
    have hdeven : ∀ k, Even (dg k j) := fun k => (hz k).2.1 (dg k) (hdg k) j hτq
    have hmono_deg : ∀ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
        (((∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ j' : st.algebra) : Laurent R r).IsHomogeneousOfDegree
          (∑ k, β k • dg k + ∑ j', γ j' • (Pi.single j' 1 : Fin r → ℤ)) := by
      intro β γ
      push_cast
      exact isHomogeneousOfDegree_mul
        (laurent_isHomogeneousOfDegree_prod _ _ _ fun k _ =>
          laurent_isHomogeneousOfDegree_pow (hdg k) _)
        (laurent_isHomogeneousOfDegree_prod _ _ _ fun j' _ =>
          laurent_isHomogeneousOfDegree_pow (Laurent.monomial_isHomogeneousOfDegree _ _) _)
    have hP : ∀ y ∈ Ideal.span Mono, y ∈ FF i ∧
        ∀ ν : Fin r → ℤ, Odd (ν j) → L (st.stageComponent y ν) ∈ K.map L := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨β, γ, hγq, hlev, rfl⟩ := hg
        refine ⟨generatedFiltration_antitoneLevel C hlev (hmono_lev β γ), fun ν hν => ?_⟩
        rw [stageComponent_of_homogeneous (hmono_deg β γ)]
        split_ifs with hνD
        · have hγj : γ j ≠ 0 := by
            intro h0
            have hD : (∑ k, β k • dg k + ∑ j', γ j' • (Pi.single j' 1 : Fin r → ℤ)) j =
                ∑ k, (β k : ℤ) * dg k j + γ j := by
              simp [Finset.sum_apply, Pi.single_apply]
            rw [hνD, hD, h0, Nat.cast_zero, add_zero] at hν
            exact (Int.not_odd_iff_even.2 (Finset.even_sum _ fun k _ =>
              (hdeven k).mul_left _)) hν
          set γ' := γ - Finsupp.single j 1 with hγ'
          have hγ : γ = γ' + Finsupp.single j 1 :=
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hγj))).symm
          have hprod : ∏ j', st.tauElem j' ^ γ j' = (∏ j', st.tauElem j' ^ γ' j') * st.tauElem j := by
            rw [hγ]
            simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
            rw [prod_pow_finsuppSingle]
          have hsum : ∑ j', (γ j' : ℝ) * ep₀ j' = ∑ j', (γ' j' : ℝ) * ep₀ j' + ep₀ j := by
            rw [hγ]
            simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
            rw [sum_mul_finsuppSingle]
          have hm' : (∏ k, z k ^ β k) * ∏ j', st.tauElem j' ^ γ' j' ∈ FF (i - e j) := by
            refine generatedFiltration_antitoneLevel C ?_ (hmono_lev β γ')
            have h3 : ep₀ j = (e j : ℝ) / N := by
              rw [he j]
              field_simp
            rw [hsum, h3] at hlev
            push_cast
            rw [sub_div]
            linarith
          apply Ideal.mem_map_of_mem
          rw [hprod, show ∀ a b c : st.algebra, a * (b * c) = c * (a * b) from fun a b c => by ring]
          exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hm'
        · rw [map_zero]
          exact zero_mem _
      | zero =>
        refine ⟨zero_mem _, fun ν _ => ?_⟩
        rw [stageComponent_zero, map_zero]
        exact zero_mem _
      | add y y' _ _ h1 h2 =>
        refine ⟨add_mem h1.1 h2.1, fun ν hν => ?_⟩
        rw [stageComponent_add, RingHom.map_add]
        exact add_mem (h1.2 ν hν) (h2.2 ν hν)
      | smul a y _ h1 =>
        refine ⟨Ideal.mul_mem_left _ _ h1.1, fun ν hν => ?_⟩
        rw [smul_eq_mul, stageComponent_mul, RingHom.map_finsetSum]
        refine Ideal.sum_mem _ fun ρ _ => ?_
        by_cases hρ : Odd ((ν - ρ) j)
        · rw [map_mul]
          exact Ideal.mul_mem_left _ _ (h1.2 _ hρ)
        · have hρ' : Odd (ρ j) := by
            rw [Int.not_odd_iff_even, Pi.sub_apply] at hρ
            have := hν.sub_even hρ
            simpa using this
          exact hS5K _ ρ (stageComponent_isHomogeneousOfDegree a ρ) hρ' _
            (hxe (stageComponent_mem (hhom i) h1.1 _))
    obtain ⟨μ, hμ⟩ := exists_stageComponent_notMem (st := st) hs
    have hμj : Even (μ j) := by
      by_contra hc
      rw [Int.not_even_iff_odd] at hc
      apply hμ
      have h2 := hS5 q hpt j hτq μ _ (stageComponent_isHomogeneousOfDegree s μ) hc
      have h3 : Ideal.span {L (st.tauElem j)} ≤ IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 hτq
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).1 (h3 h2)
    have h4 := (hP _ hsx).2 (μ + l) (by rw [Pi.add_apply]; exact hμj.add_odd hodd)
    rw [stageComponent_mul_homogeneous _ _ hxl] at h4
    obtain ⟨t, ht, htx⟩ := localization_exists_mul_mem q K h4
    refine ⟨t * st.stageComponent s μ, ?_, by rwa [mul_assoc]⟩
    intro h
    rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    exacts [ht h, hμ h]
  · have h1 := hS5 q hpt j hτq l x hxl hodd
    have h1' : L x ∈ (Ideal.span {st.tauElem j}).map L := by
      rwa [Ideal.map_span, Set.image_singleton]
    obtain ⟨s₁, hs₁, hs₁x⟩ := localization_exists_mul_mem q _ h1'
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hs₁x
    have hC1 : ¬ C 1 ≤ q := by
      intro hle
      have := Ideal.map_mono (f := L) hle
      rw [hout q hpt hqS, Localization.AtPrime.map_eq_maximalIdeal] at this
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 this)
    obtain ⟨u, hu, huq⟩ := Set.not_subset.1
      (generatedFiltration_not_le C q hC1 (((i - e j : ℤ) : ℝ) / N))
    refine ⟨u * s₁, fun h => ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      exacts [huq h, hs₁ h]
    · rw [mul_assoc, ← hw]
      exact Ideal.mem_span_singleton_mul.2 ⟨u * w, Ideal.mul_mem_right _ _ hu, by ring⟩

end LargeCharacteristic

end
