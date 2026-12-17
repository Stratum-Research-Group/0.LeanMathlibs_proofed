import LargeCharacteristic.Excellent.Descent.Step
import LargeCharacteristic.Excellent.Descent.Localize
import LargeCharacteristic.Excellent.Descent.Completion
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompleteLocal

set_option linter.style.haveILetI false

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

private theorem lowerDimension_atMaximal {N : ℕ} (g : Gauge N) :
    io g (Localization.AtPrime (maximalIdeal O)) = io g O ∧
      centre g (Localization.AtPrime (maximalIdeal O)) =
        (centre g O).map (algebraMap O (Localization.AtPrime (maximalIdeal O))) ∧
      ∀ a : ℝ, ideal g (Localization.AtPrime (maximalIdeal O)) a =
        (ideal g O a).map (algebraMap O (Localization.AtPrime (maximalIdeal O))) := by
  have H : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx =>
    IsLocalRing.notMem_maximalIdeal.mp hx
  let e : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) :=
    IsLocalization.atUnits O (maximalIdeal O).primeCompl H
  have hfun : ⇑e.toRingEquiv = ⇑(algebraMap O (Localization.AtPrime (maximalIdeal O))) := by
    funext x
    simpa using e.commutes x
  have he : ∀ I : Ideal O,
      I.map e.toRingEquiv = I.map (algebraMap O (Localization.AtPrime (maximalIdeal O))) := by
    intro I
    unfold Ideal.map
    rw [hfun]
  obtain ⟨h1, h2, h3, h4⟩ := congr_ringEquiv g e.toRingEquiv
  refine ⟨?_, by rw [h4, he], fun a => by rw [h3, he]⟩
  simp only [io, h1, h2]

private theorem lowerDimension_exists_nat {x : WithBot ℕ∞} {n : ℕ} (h : x < (n : WithBot ℕ∞))
    (h0 : 0 ≤ x) : ∃ m : ℕ, m < n ∧ x ≤ (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe m => exact ⟨m, by exact_mod_cast h, le_rfl⟩

private theorem lowerDimension_atPrime (g : Gauge (d + 2)) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (y : Ideal O) [y.IsPrime]
    (hy : y ≠ maximalIdeal O) : DescentAt g (Localization.AtPrime y) := by
  have hlt := ringKrullDim_localization_lt y hy
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime y) :=
    ringKrullDim_nonneg_of_nontrivial
  obtain ⟨m, hm, hle⟩ := lowerDimension_exists_nat (hlt.trans_le hdim) h0
  exact hIH m hm _ (eftLocal_localization hO y) hle

private theorem lowerDimension_exists_coheightOne (p : ℕ) [Fact p.Prime] [CharP k p]
    (hO : ExcLocal k d O) (y : Ideal O) [y.IsPrime] (hy : y ≠ maximalIdeal O) :
    ∃ (y₁ : Ideal O) (_ : y₁.IsPrime) (y' : Ideal (Completion O)) (_ : y'.IsPrime),
      y ≤ y₁ ∧ y₁ ≠ maximalIdeal O ∧ ringKrullDim (O ⧸ y₁) = 1 ∧
        y' ∈ (y₁.map (algebraMap O (Completion O))).minimalPrimes ∧
        y'.comap (algebraMap O (Completion O)) = y₁ := by
  obtain ⟨y₁, hy₁, hyy₁, hy₁m, hdim₁⟩ := exists_le_ringKrullDim_quotient_eq_one y hy
  have hle : y₁.map (algebraMap O (Completion O)) ≤ maximalIdeal (Completion O) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_mono (le_maximalIdeal hy₁.ne_top)
  obtain ⟨y', hmin, -⟩ := Ideal.exists_minimalPrimes_le hle
  have hy' : y'.IsPrime := hmin.1.1
  exact ⟨y₁, hy₁, y', hy', hyy₁, hy₁m, hdim₁, hmin, comap_eq_of_mem_minimalPrimes p hO y₁ y' hmin⟩

theorem lowerDimension_io_le (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (y : Ideal O) [y.IsPrime] :
    io g O ≤ io g (Localization.AtPrime y) := by
  by_cases hy : y = maximalIdeal O
  · subst hy
    exact (lowerDimension_atMaximal g).1.ge
  · obtain ⟨y₁, hy₁, y', hy', hyy₁, hy₁m, hdim₁, hmin, hc⟩ :=
      lowerDimension_exists_coheightOne p hO y hy
    have hdesc₁ := lowerDimension_atPrime g n hIH hO hdim y₁ hy₁m
    exact (comparison_step g hg hO y₁ hdim₁ y' hmin hc hdesc₁).1.trans
      (io_atPrime_le_of_le g y y₁ hyy₁ hdesc₁).1

private theorem lowerDimension_centreIdeal_le_plusIdeal {σ κ : Type*} [Fintype σ] [Field κ]
    (C : Centre σ κ) {a : ℝ} (ha : 0 < a) : C.ideal a ≤ C.plusIdeal := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hex : ∃ s, b s ≠ 0 ∧ 0 < C.w s := by
    by_contra hno
    push Not at hno
    have hzero : exponentWeight C.w b = 0 := by
      unfold exponentWeight
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases eq_or_ne (b s) 0 with h | h
      · simp [h]
      · simp [le_antisymm (hno s h) (C.nonneg s)]
    linarith
  obtain ⟨s, hs, hw⟩ := hex
  have hYs : C.Y s ∈ C.plusIdeal := Ideal.subset_span ⟨s, hw, rfl⟩
  have hdvd : C.Y s ∣ familyMonomial C.Y b := by
    unfold familyMonomial
    exact (dvd_pow_self (C.Y s) hs).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
  exact Ideal.mem_of_dvd _ hdvd hYs

private theorem lowerDimension_charP (p : ℕ) [CharP k p] :
    CharP (ResidueField (Completion O)) p :=
  charP_of_injective_ringHom (f := (residue (Completion O)).comp
    ((algebraMap O (Completion O)).comp (algebraMap k O))) (RingHom.injective _) p

private theorem lowerDimension_dIdeal_le {D : Type u} [CommRing D] [IsLocalRing D] {N : ℕ}
    [NeZero N] [CharP (ResidueField D) p] (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p) (hdim : ringKrullDim D < N) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ClassDD.dIdeal D g 1 ≤ ClassDD.dIdeal D g a ∧ ClassDD.dIdeal D g a ≤ ClassDD.pStar D g := by
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal (p := p) hD g hg hdim
  rw [ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1,
    ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ one_pos le_rfl,
    ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ]
  exact ⟨sup_le_sup_left (Ideal.map_mono (C.ideal_antitone ha1)) _,
    sup_le_sup_left (Ideal.map_mono (lowerDimension_centreIdeal_le_plusIdeal C ha)) _⟩

private theorem lowerDimension_completion (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O) :
    IsClassDD (Completion O) ∧ ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) ∧
      IsNoetherianRing (Completion O) := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  refine ⟨isClassDD_completion p hO, ?_, completion_isNoetherianRing O p⟩
  rw [completion_ringKrullDim O p]
  refine hO.dim_le.trans_lt ?_
  exact_mod_cast (by omega : d + 1 < d + 2)

private theorem lowerDimension_radical_ideal (g : Gauge (d + 2)) (hg : g.Good p)
    (hO : ExcLocal k d O) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (ideal g O a).radical = centre g O := by
  obtain ⟨hCD, hdimD, -⟩ := lowerDimension_completion p hO
  haveI := lowerDimension_charP (k := k) (O := O) p
  have hPprime := ClassDD.pStar_isPrime (p := p) hCD g hg hdimD
  obtain ⟨h1a, hale⟩ := lowerDimension_dIdeal_le (p := p) hCD g hg hdimD ha ha1
  have hr : (ClassDD.dIdeal (Completion O) g a).radical = ClassDD.pStar (Completion O) g :=
    le_antisymm ((Ideal.radical_mono hale).trans hPprime.radical.le) (Ideal.radical_mono h1a)
  unfold ideal centre
  rw [← Ideal.comap_radical, hr]

private theorem lowerDimension_map_comap (p : ℕ) [Fact p.Prime] [CharP k p]
    {I : Ideal (Completion O)} {j : ℕ} (hj : maximalIdeal (Completion O) ^ j ≤ I) :
    (I.comap (algebraMap O (Completion O))).map (algebraMap O (Completion O)) = I := by
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI := completion_isNoetherianRing O p
  obtain ⟨-, hsurj⟩ := flatLocal_quotient_pow_bijective (A := O) (B := Completion O)
    AdicCompletion.maximalIdeal_eq_map.symm (AdicCompletion.residueField_map_bijective O) j
  refine le_antisymm Ideal.map_comap_le fun z hz => ?_
  obtain ⟨x, hx⟩ := hsurj z
  have hxI : algebraMap O (Completion O) x ∈ I := by
    have := I.sub_mem hz (hj hx)
    simpa using this
  have hpow : (maximalIdeal O ^ j).map (algebraMap O (Completion O)) =
      maximalIdeal (Completion O) ^ j := by
    rw [Ideal.map_pow, ← AdicCompletion.maximalIdeal_eq_map]
  have hle : maximalIdeal O ^ j ≤ I.comap (algebraMap O (Completion O)) :=
    Ideal.map_le_iff_le_comap.mp (hpow ▸ hj)
  have h1 : z - algebraMap O (Completion O) x ∈
      (I.comap (algebraMap O (Completion O))).map (algebraMap O (Completion O)) := by
    rw [← hpow] at hx
    exact Ideal.map_mono hle hx
  have h2 : algebraMap O (Completion O) x ∈
      (I.comap (algebraMap O (Completion O))).map (algebraMap O (Completion O)) :=
    Ideal.mem_map_of_mem _ hxI
  simpa using Ideal.add_mem _ h1 h2

theorem lowerDimension_descentAt_of_centre_eq_maximalIdeal (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) (hP : centre g O = maximalIdeal O) :
    DescentAt g O := by
  obtain ⟨hCD, hdimD, hnoeth⟩ := lowerDimension_completion p hO
  haveI := lowerDimension_charP (k := k) (O := O) p
  have hPprime := ClassDD.pStar_isPrime (p := p) hCD g hg hdimD
  have hPm : ClassDD.pStar (Completion O) g = maximalIdeal (Completion O) := by
    refine le_antisymm (le_maximalIdeal hPprime.ne_top) ?_
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.map_le_iff_le_comap.mpr hP.ge
  have hym : ∀ (y : Ideal O) [y.IsPrime], centre g O ≤ y → y = maximalIdeal O := fun y hyP h =>
    le_antisymm (le_maximalIdeal hyP.ne_top) (by rw [← hP]; exact h)
  refine
    { centre_isPrime := by rw [hP]; infer_instance
      map_centre := by rw [hP, hPm, AdicCompletion.maximalIdeal_eq_map]
      map_ideal := fun a ha ha1 => ?_
      ideal_isPrimary := fun a ha ha1 => Ideal.isPrimary_of_isMaximal_radical (by
        rw [lowerDimension_radical_ideal g hg hO a ha ha1, hP]; infer_instance)
      radical_ideal := lowerDimension_radical_ideal g hg hO
      io_le := fun y _ => lowerDimension_io_le g hg n hIH hO hdim y
      io_eq_iff := fun y hyP => ⟨fun heq => ?_, fun h => ?_⟩
      centre_localization := fun y hyP h => ?_
      ideal_localization := fun y hyP h a _ _ => ?_ }
  · obtain ⟨h1a, -⟩ := lowerDimension_dIdeal_le (p := p) hCD g hg hdimD ha ha1
    have hfg : (maximalIdeal (Completion O)).FG := (maximalIdeal _).fg_of_isNoetherianRing
    obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
      (show maximalIdeal (Completion O) ≤ (ClassDD.dIdeal (Completion O) g 1).radical from hPm.ge)
      hfg
    exact lowerDimension_map_comap (k := k) p (hj.trans h1a)
  · by_contra hPy
    have hy : y ≠ maximalIdeal O := fun h => hPy (by rw [h]; exact hP.le)
    obtain ⟨y₁, hy₁, y', hy', hyy₁, hy₁m, hdim₁, hmin, hc⟩ :=
      lowerDimension_exists_coheightOne p hO y hy
    have hdesc₁ := lowerDimension_atPrime g n hIH hO hdim y₁ hy₁m
    obtain ⟨h1, h2, -⟩ := comparison_step g hg hO y₁ hdim₁ y' hmin hc hdesc₁
    have h3 := (io_atPrime_le_of_le g y y₁ hyy₁ hdesc₁).1
    have heq₁ : io g (Localization.AtPrime y₁) = io g O := le_antisymm (h3.trans heq.le) h1
    have hle : centre g O ≤ y₁ := by
      rw [← hc]
      exact Ideal.comap_mono (h2.mp heq₁)
    exact hy₁m (le_antisymm (le_maximalIdeal hy₁.ne_top) (by rw [← hP]; exact hle))
  · obtain rfl := hym y h
    exact (lowerDimension_atMaximal g).1
  · obtain rfl := hym y h
    exact (lowerDimension_atMaximal g).2.1
  · obtain rfl := hym y h
    exact (lowerDimension_atMaximal g).2.2 a

private theorem lowerDimension_eq_of_map_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    (hO : ExcLocal k d O) (y₁ : Ideal O) [y₁.IsPrime] (y' : Ideal (Completion O)) [y'.IsPrime]
    (hc : y'.comap (algebraMap O (Completion O)) = y₁) {I J : Ideal (Localization.AtPrime y₁)}
    (h : I.map (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) =
      J.map (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm)) : I = J := by
  haveI := hO.isDomain
  haveI : CharP O p := charP_of_injective_algebraMap (algebraMap k O).injective p
  haveI : IsNoetherianRing (Completion O) := completion_isNoetherianRing O p
  have hflat := (excFormalFibre_fs (p := p) hO.excellent y₁ y' hc).1
  have h' : I.map (excFormalFibreMap y₁ y' hc) = J.map (excFormalFibreMap y₁ y' hc) := by
    rw [show excFormalFibreMap y₁ y' hc = (algebraMap (Localization.AtPrime y')
        (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))).comp
        (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) from rfl,
      ← Ideal.map_map, ← Ideal.map_map, h]
  haveI : IsLocalHom (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) :=
    Localization.isLocalHom_localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm
  have hloc : IsLocalHom (excFormalFibreMap y₁ y' hc) := RingHom.isLocalHom_comp _ _
  letI := (excFormalFibreMap y₁ y' hc).toAlgebra
  haveI : Module.Flat (Localization.AtPrime y₁)
      (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')) := hflat
  haveI : IsLocalHom (algebraMap (Localization.AtPrime y₁)
      (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) := hloc
  haveI : Module.FaithfullyFlat (Localization.AtPrime y₁)
      (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := AdicCompletion
      (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')) I,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := AdicCompletion
      (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')) J]
  exact congrArg (Ideal.comap (algebraMap (Localization.AtPrime y₁) (AdicCompletion
    (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y')))) h'

private theorem lowerDimension_map_map (y₁ : Ideal O) [y₁.IsPrime] (y' : Ideal (Completion O))
    [y'.IsPrime] (hc : y'.comap (algebraMap O (Completion O)) = y₁) (I : Ideal O) :
    (I.map (algebraMap O (Localization.AtPrime y₁))).map
        (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) =
      (I.map (algebraMap O (Completion O))).map
        (algebraMap (Completion O) (Localization.AtPrime y')) := by
  have hcomp : (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm).comp
      (algebraMap O (Localization.AtPrime y₁)) =
      (algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap O (Completion O)) :=
    RingHom.ext fun x => Localization.localRingHom_to_map y₁ y' (algebraMap O (Completion O))
      hc.symm x
  rw [Ideal.map_map, Ideal.map_map, hcomp]

private theorem lowerDimension_atCoheightOne (g : Gauge (d + 2)) (hg : g.Good p)
    (hO : ExcLocal k d O)
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hD : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a)
    (y₁ : Ideal O) [y₁.IsPrime] (hy₁ : ringKrullDim (O ⧸ y₁) = 1)
    (y' : Ideal (Completion O)) [y'.IsPrime]
    (hy' : y' ∈ (y₁.map (algebraMap O (Completion O))).minimalPrimes)
    (hc : y'.comap (algebraMap O (Completion O)) = y₁)
    (hdesc₁ : DescentAt g (Localization.AtPrime y₁))
    (heq₁ : io g (Localization.AtPrime y₁) = io g O) :
    centre g (Localization.AtPrime y₁) =
        (centre g O).map (algebraMap O (Localization.AtPrime y₁)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ideal g (Localization.AtPrime y₁) a =
        (ideal g O a).map (algebraMap O (Localization.AtPrime y₁)) := by
  obtain ⟨-, h2, h3⟩ := comparison_step g hg hO y₁ hy₁ y' hy' hc hdesc₁
  obtain ⟨hI, hPc⟩ := h3 (h2.mp heq₁)
  refine ⟨lowerDimension_eq_of_map_eq p hO y₁ y' hc ?_,
    fun a ha ha1 => lowerDimension_eq_of_map_eq p hO y₁ y' hc ?_⟩
  · rw [hPc, lowerDimension_map_map y₁ y' hc, hPD]
  · rw [hI a ha ha1, lowerDimension_map_map y₁ y' hc, hD a ha ha1]

private theorem lowerDimension_disjoint {y y₁ : Ideal O} [y₁.IsPrime] (hyy₁ : y ≤ y₁) :
    Disjoint (y₁.primeCompl : Set O) y :=
  Set.disjoint_left.mpr fun _ hx hxy => hx (hyy₁ hxy)

private theorem lowerDimension_transport {N : ℕ} (g : Gauge N) (y y₁ : Ideal O) [y.IsPrime]
    [y₁.IsPrime] (hyy₁ : y ≤ y₁) (hdesc₁ : DescentAt g (Localization.AtPrime y₁))
    (hP₁ : centre g (Localization.AtPrime y₁) =
      (centre g O).map (algebraMap O (Localization.AtPrime y₁)))
    (hI₁ : ∀ a : ℝ, 0 < a → a ≤ 1 → ideal g (Localization.AtPrime y₁) a =
      (ideal g O a).map (algebraMap O (Localization.AtPrime y₁)))
    (hPy : centre g O ≤ y) :
    centre g (Localization.AtPrime y) = (centre g O).map (algebraMap O (Localization.AtPrime y)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ideal g (Localization.AtPrime y) a =
        (ideal g O a).map (algebraMap O (Localization.AtPrime y)) := by
  have hdisj := lowerDimension_disjoint (y := y) (y₁ := y₁) hyy₁
  obtain ⟨Y, hYdef⟩ : ∃ Y : Ideal (Localization.AtPrime y₁),
      Y = y.map (algebraMap O (Localization.AtPrime y₁)) := ⟨_, rfl⟩
  haveI hY : Y.IsPrime := by
    rw [hYdef]
    exact IsLocalization.isPrime_of_isPrime_disjoint y₁.primeCompl _ y ‹_› hdisj
  have hYc : Y.comap (algebraMap O (Localization.AtPrime y₁)) = y := by
    rw [hYdef]
    exact IsLocalization.under_map_of_isPrime_disjoint y₁.primeCompl _ ‹_› hdisj
  have hsub : (Y.comap (algebraMap O (Localization.AtPrime y₁))).primeCompl = y.primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, hYc]
  haveI : IsLocalization y.primeCompl (Localization.AtPrime Y) := by
    have h : IsLocalization (Y.comap (algebraMap O (Localization.AtPrime y₁))).primeCompl
        (Localization.AtPrime Y) :=
      IsLocalization.isLocalization_atPrime_localization_atPrime (M := y₁.primeCompl) Y
    rw [hsub] at h
    exact h
  let e : Localization.AtPrime Y ≃ₐ[O] Localization.AtPrime y :=
    IsLocalization.algEquiv y.primeCompl (Localization.AtPrime Y) (Localization.AtPrime y)
  have hcomp : (e.toRingEquiv : Localization.AtPrime Y →+* Localization.AtPrime y).comp
      ((algebraMap (Localization.AtPrime y₁) (Localization.AtPrime Y)).comp
        (algebraMap O (Localization.AtPrime y₁))) = algebraMap O (Localization.AtPrime y) := by
    refine RingHom.ext fun x => ?_
    change e (algebraMap (Localization.AtPrime y₁) (Localization.AtPrime Y)
      (algebraMap O (Localization.AtPrime y₁) x)) = algebraMap O (Localization.AtPrime y) x
    rw [← IsScalarTower.algebraMap_apply]
    exact e.commutes x
  have hmap3 : ∀ I : Ideal O, ((I.map (algebraMap O (Localization.AtPrime y₁))).map
      (algebraMap (Localization.AtPrime y₁) (Localization.AtPrime Y))).map e.toRingEquiv =
      I.map (algebraMap O (Localization.AtPrime y)) := by
    intro I
    rw [← hcomp, ← Ideal.map_map, ← Ideal.map_map]
    rfl
  have hPY : centre g (Localization.AtPrime y₁) ≤ Y := by
    rw [hP₁, hYdef]
    exact Ideal.map_mono hPy
  obtain ⟨-, -, hI, hP⟩ := congr_ringEquiv g e.toRingEquiv
  refine ⟨?_, fun a ha ha1 => ?_⟩
  · rw [hP, hdesc₁.centre_localization Y hPY, hP₁, hmap3]
  · rw [hI a, hdesc₁.ideal_localization Y hPY a ha ha1, hI₁ a ha ha1, hmap3]

theorem lowerDimension_io_eq_iff (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → DescentUpTo k d g m) (hO : ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) [(centre g O).IsPrime]
    (hio : io g (Localization.AtPrime (centre g O)) = io g O)
    (hPD : (centre g O).map (algebraMap O (Completion O)) = ClassDD.pStar (Completion O) g)
    (hD : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (ideal g O a).map (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a)
    (y : Ideal O) [y.IsPrime] :
    (io g (Localization.AtPrime y) = io g O ↔ centre g O ≤ y) ∧
      (centre g O ≤ y →
        centre g (Localization.AtPrime y) =
            (centre g O).map (algebraMap O (Localization.AtPrime y)) ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 →
            ideal g (Localization.AtPrime y) a =
              (ideal g O a).map (algebraMap O (Localization.AtPrime y))) := by
  by_cases hy : y = maximalIdeal O
  · subst hy
    have hPm : centre g O ≤ maximalIdeal O := le_maximalIdeal ‹(centre g O).IsPrime›.ne_top
    obtain ⟨h1, h2, h3⟩ := lowerDimension_atMaximal (O := O) g
    exact ⟨⟨fun _ => hPm, fun _ => h1⟩, fun _ => ⟨h2, fun a _ _ => h3 a⟩⟩
  have hback : centre g O ≤ y → io g (Localization.AtPrime y) = io g O := fun h =>
    le_antisymm
      ((io_atPrime_le_of_le g (centre g O) y h (lowerDimension_atPrime g n hIH hO hdim y hy)).1.trans
        hio.le)
      (lowerDimension_io_le g hg n hIH hO hdim y)
  obtain ⟨y₁, hy₁, y', hy', hyy₁, hy₁m, hdim₁, hmin, hc⟩ :=
    lowerDimension_exists_coheightOne p hO y hy
  have hdesc₁ := lowerDimension_atPrime g n hIH hO hdim y₁ hy₁m
  have h1 := (comparison_step g hg hO y₁ hdim₁ y' hmin hc hdesc₁).1
  have h3 := io_atPrime_le_of_le g y y₁ hyy₁ hdesc₁
  have heq₁ : io g (Localization.AtPrime y) = io g O → io g (Localization.AtPrime y₁) = io g O :=
    fun heq => le_antisymm (h3.1.trans heq.le) h1
  have hext : io g (Localization.AtPrime y) = io g O →
      centre g (Localization.AtPrime y₁) =
          (centre g O).map (algebraMap O (Localization.AtPrime y₁)) ∧
        ∀ a : ℝ, 0 < a → a ≤ 1 → ideal g (Localization.AtPrime y₁) a =
          (ideal g O a).map (algebraMap O (Localization.AtPrime y₁)) := fun heq =>
    lowerDimension_atCoheightOne g hg hO hPD hD y₁ hdim₁ y' hmin hc hdesc₁ (heq₁ heq)
  have hforward : io g (Localization.AtPrime y) = io g O → centre g O ≤ y := by
    intro heq
    obtain ⟨hP₁, -⟩ := hext heq
    have hle := h3.2.mp (heq.trans (heq₁ heq).symm)
    rw [hP₁] at hle
    calc centre g O
        ≤ ((centre g O).map (algebraMap O (Localization.AtPrime y₁))).comap
            (algebraMap O (Localization.AtPrime y₁)) := Ideal.le_comap_map
      _ ≤ (y.map (algebraMap O (Localization.AtPrime y₁))).comap
            (algebraMap O (Localization.AtPrime y₁)) := Ideal.comap_mono hle
      _ = y := IsLocalization.under_map_of_isPrime_disjoint y₁.primeCompl _ ‹_›
            (lowerDimension_disjoint hyy₁)
  refine ⟨⟨hforward, hback⟩, fun h => ?_⟩
  obtain ⟨hP₁, hI₁⟩ := hext (hback h)
  exact lowerDimension_transport g y y₁ hyy₁ hdesc₁ hP₁ hI₁ h

end Descent

end LargeCharacteristic.Excellent

end
