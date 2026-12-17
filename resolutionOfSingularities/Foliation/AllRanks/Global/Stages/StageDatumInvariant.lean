import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Global.Stages.StageDataStep
import Foliation.AllRanks.Global.Stages.PresentationInvariantHolds
import Foliation.AllRanks.Global.Stages.JacobianGenerators

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.StageDatumInvariant

open MvPolynomial Resolution

theorem ideal_generated_near_prime_of_etale_away {M0 M : Type v} [CommRing M0] [CommRing M] (σ0 : M0 →+* M)
    (q : Ideal M) [hq : q.IsPrime] {n : ℕ} (f : Fin n → M0)
    (hgen : ∀ y ∈ q.comap σ0, ∃ u ∉ q.comap σ0, u * y ∈ Ideal.span (Set.range f))
    (g0 : M) (hg0 : g0 ∉ q)
    (het : @Algebra.Etale M0 (Localization.Away g0) _ _
      ((algebraMap M (Localization.Away g0)).comp σ0).toAlgebra) :
    ∀ y ∈ q, ∃ u ∉ q, u * y ∈ Ideal.span (Set.range (fun l => σ0 (f l))) := by
  classical
  let T := Localization.Away g0
  letI : Algebra M0 T := ((algebraMap M T).comp σ0).toAlgebra
  haveI : Algebra.Etale M0 T := het
  let P := q.comap σ0
  let Q : Ideal T := q.map (algebraMap M T)
  have hdisj : Disjoint (Submonoid.powers g0 : Set M) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hg0 (hq.mem_of_pow_mem k hk)
  haveI hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g0) T q hq hdisj
  have hQc : Q.comap (algebraMap M T) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g0) T hq hdisj
  have hPQ : P = Q.comap (algebraMap M0 T) := by
    show q.comap σ0 = Q.comap ((algebraMap M T).comp σ0)
    rw [← Ideal.comap_comap, hQc]
  let R0 := Localization.AtPrime P
  let S := Localization.AtPrime Q
  let φ : R0 →+* S := Localization.localRingHom P Q (algebraMap M0 T) hPQ
  letI : Algebra R0 S := φ.toAlgebra
  haveI : IsScalarTower M0 R0 S := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap M0 S x = φ (algebraMap M0 R0 x)
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply M0 T S])
  haveI : IsLocalHom (algebraMap R0 S) := Localization.isLocalHom_localRingHom P Q _ hPQ
  haveI : Algebra.FormallyUnramified T S :=
    Algebra.FormallyUnramified.of_isLocalization (R := T) (Rₘ := S) Q.primeCompl
  haveI : Algebra.FormallyUnramified M0 S := Algebra.FormallyUnramified.comp M0 T S
  haveI : Algebra.FormallyUnramified R0 S := Algebra.FormallyUnramified.of_restrictScalars M0 R0 S
  haveI : Algebra.EssFiniteType M0 S := inferInstance
  haveI : Algebra.EssFiniteType R0 S := Algebra.EssFiniteType.of_comp M0 R0 S
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := R0) (S := S)
  have hR0 : IsLocalRing.maximalIdeal R0 ≤ (Ideal.span (Set.range f)).map (algebraMap M0 R0) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.map_le_iff_le_comap.mpr (fun y hy => ?_)
    obtain ⟨u, hu, huy⟩ := hgen y hy
    have h1 : algebraMap M0 R0 (u * y) ∈ (Ideal.span (Set.range f)).map (algebraMap M0 R0) :=
      Ideal.mem_map_of_mem _ huy
    have hu' : IsUnit (algebraMap M0 R0 u) := IsLocalization.map_units R0 (⟨u, hu⟩ : P.primeCompl)
    rw [map_mul] at h1
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp h1
  have hS : IsLocalRing.maximalIdeal S ≤
      (Ideal.span (Set.range (fun l => σ0 (f l)))).map (algebraMap M S) := by
    rw [← hmax]
    refine (Ideal.map_mono hR0).trans ?_
    rw [Ideal.map_map, Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    apply le_of_eq; congr 2; funext l
    show algebraMap R0 S (algebraMap M0 R0 (f l)) = algebraMap M S (σ0 (f l))
    rw [← IsScalarTower.algebraMap_apply M0 R0 S, IsScalarTower.algebraMap_apply M0 T S,
      IsScalarTower.algebraMap_apply M T S]
    rfl
  intro y hy
  have hyS : algebraMap M S y ∈ IsLocalRing.maximalIdeal S := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S (Q.comap (algebraMap M T)), hQc]
    exact hy
  have hyN := hS hyS
  rw [IsLocalization.mem_map_algebraMap_iff (Q.comap (algebraMap M T)).primeCompl S] at hyN
  obtain ⟨⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩, hxe⟩ := hyN
  simp only at hxe
  rw [← map_mul, IsLocalization.eq_iff_exists (Q.comap (algebraMap M T)).primeCompl S] at hxe
  obtain ⟨⟨c, hc⟩, hce⟩ := hxe
  have hc' : c ∉ q := by rw [← hQc]; exact hc
  have hx2' : x2 ∉ q := by rw [← hQc]; exact hx2
  refine ⟨c * x2, fun h => (hq.mem_or_mem h).elim hc' hx2', ?_⟩
  have : c * x2 * y = c * x1 := by simp only at hce; rw [← hce]; ring
  rw [this]; exact Ideal.mul_mem_left _ _ hx1

theorem act_sum_mul {M : Type v} [CommRing M] (Δ : DerivationDatum M) {ι : Type*} (s : Finset ι)
    (w : ι → M) (ζ : ι → Fin Δ.rank → M) (y : M) :
    Δ.action (fun i => ∑ k ∈ s, w k * ζ k i) y = ∑ k ∈ s, w k * Δ.action (ζ k) y := by
  unfold DerivationDatum.action
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Foliation.AllRanks.Global.Stages.StageDatumInvariant

namespace Foliation.AllRanks.Global.Stages

open MvPolynomial Resolution TypeZero StageDatumInvariant

set_option maxHeartbeats 1000000 in
theorem stageInvAllOnes_of_existsJacobianGenerators (hJ : ExistsJacobianGenerators.{v}) : StageInvAllOnes.{u, v} := by
  intro E _ A B _ _ _ ρ n δ cT pi b jB hP hjB D0 hD D hS
  classical
  obtain ⟨hdat, ⟨hr, g, hgdet, hg⟩, _hft, hsp, _hlog, hπσ, hRk, _halg, ⟨g0, hg0, het⟩, hRu⟩ := hS
  obtain ⟨f, hf, hdet, hgen⟩ := hJ δ cT pi b hP
  haveI := hP.isDomain_target
  let q := RingHom.ker D.π
  haveI hq : q.IsPrime := RingHom.ker_isPrime _
  have hπσ' : ∀ y, D.π (D.σ0 y) = jB (aeval b y) := fun y => by
    rw [← RingHom.comp_apply, hπσ]; rfl
  have hq0 : q.comap D.σ0 = presentationKer (A := A) b := by
    ext y
    rw [Ideal.mem_comap, RingHom.mem_ker, hπσ', map_eq_zero_iff _ hjB]
    exact RingHom.mem_ker.symm
  have hgen' := ideal_generated_near_prime_of_etale_away D.σ0 q f (by rw [hq0]; exact hgen) g0 hg0 het

  have hpd : ∀ k g, D0 (Fin.natAdd ρ k) g = pderiv k g := by
    intro k g
    have := Presentation.mvPolynomial_derivation_eq_zero (D0 (Fin.natAdd ρ k) - (pderiv k).restrictScalars ℤ)
      (fun x => by simp [hD.2.2.1]) (fun j => by
        rw [Derivation.sub_apply, hD.2.2.2, Derivation.coe_restrictScalars, pderiv_X, Pi.single_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h, Ne.symm h]) g
    rw [Derivation.sub_apply, sub_eq_zero] at this
    exact this

  let L := Localization.Away D.rootProduct
  let ι : D.M →+* L := algebraMap D.M L
  let F : (Fin n × Fin (ρ + n)) ⊕ Unit → L := fun t => match t with
    | Sum.inl ki => g.adjugate (Fin.natAdd ρ ki.1) ki.2
    | Sum.inr _ => g.det
  obtain ⟨⟨bb, hbb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers D.rootProduct) F
  have hint' : ∀ t, ∃ x : D.M, ι x = bb • F t := fun t => hint t
  choose aa haa using hint'
  have hbbι : ∀ t, ι (aa t) = ι bb * F t := fun t => by rw [haa, Algebra.smul_def]
  have hkey : ∀ k f', ι (∑ i : Fin (ρ + n), aa (Sum.inl (k, i)) * D.Δ.derivation (Fin.cast hr.symm i) (D.σ0 f')) =
      ι (aa (Sum.inr ()) * D.σ0 (pderiv k f')) := by
    intro k f'
    rw [map_sum]
    have h1 : ∀ i, ι (aa (Sum.inl (k, i)) * D.Δ.derivation (Fin.cast hr.symm i) (D.σ0 f')) =
        ι bb * (g.adjugate (Fin.natAdd ρ k) i * ∑ j, g i j * ι (D.σ0 (D0 j f'))) := by
      intro i; rw [map_mul, hg, hbbι]; simp only [F]; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
    have h2 : ∑ i, g.adjugate (Fin.natAdd ρ k) i * ∑ j, g i j * ι (D.σ0 (D0 j f')) =
        g.det * ι (D.σ0 (D0 (Fin.natAdd ρ k) f')) := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have : ∀ j, ∑ i, g.adjugate (Fin.natAdd ρ k) i * g i j = (g.adjugate * g) (Fin.natAdd ρ k) j :=
        fun j => (Matrix.mul_apply ..).symm
      simp_rw [this, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h2, hpd, map_mul, hbbι]; simp only [F]; ring

  let Xd : Fin n × Fin n → D.M := fun kl =>
    (∑ i : Fin (ρ + n), aa (Sum.inl (kl.1, i)) * D.Δ.derivation (Fin.cast hr.symm i) (D.σ0 (f kl.2))) -
      aa (Sum.inr ()) * D.σ0 (pderiv kl.1 (f kl.2))
  have hXd : ∀ kl, ∃ m : Submonoid.powers D.rootProduct, (m : D.M) * Xd kl = 0 := fun kl =>
    (IsLocalization.map_eq_zero_iff (Submonoid.powers D.rootProduct) L (Xd kl)).mp (by
      show ι (Xd kl) = 0
      simp only [Xd, map_sub]; rw [hkey, sub_self])
  choose mm hmm using hXd
  let c0 : D.M := ∏ kl, (mm kl : D.M)
  have hc0 : ∀ kl, c0 * Xd kl = 0 := by
    intro kl
    obtain ⟨r, hr'⟩ := Finset.dvd_prod_of_mem (fun kl => (mm kl : D.M)) (Finset.mem_univ kl)
    show c0 * Xd kl = 0
    rw [show c0 = (mm kl : D.M) * r from hr', mul_comm (mm kl : D.M) r, mul_assoc, hmm, mul_zero]

  let πL : L →+* E := IsLocalization.Away.lift D.rootProduct (g := D.π) (isUnit_iff_ne_zero.mpr hsp)
  have hπL : ∀ x, πL (ι x) = D.π x := fun x => IsLocalization.lift_eq _ x
  have hpow : ∀ m : Submonoid.powers D.rootProduct, D.π m ≠ 0 := by
    rintro ⟨_, k, rfl⟩; rw [map_pow]; exact pow_ne_zero _ hsp
  have hdg : D.π (aa (Sum.inr ())) ≠ 0 := by
    rw [← hπL, hbbι, map_mul, hπL]
    exact mul_ne_zero (hpow ⟨bb, hbb⟩) ((hgdet.map πL).ne_zero)
  have hc0π : D.π c0 ≠ 0 := by
    simp only [c0, map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun kl _ => hpow (mm kl))
  obtain ⟨c, hc_def⟩ : ∃ c : D.M, c = c0 * aa (Sum.inr ()) := ⟨_, rfl⟩
  have hcπ : D.π c ≠ 0 := by rw [hc_def, map_mul]; exact mul_ne_zero hc0π hdg

  let ζ : Fin n → Fin D.Δ.rank → D.M := fun k i' => c0 * aa (Sum.inl (k, Fin.cast hr i'))
  have hζ : ∀ k l, D.Δ.action (ζ k) (D.σ0 (f l)) = c * D.σ0 (pderiv k (f l)) := by
    intro k l
    have h1 : D.Δ.action (ζ k) (D.σ0 (f l)) =
        c0 * ∑ i : Fin (ρ + n), aa (Sum.inl (k, i)) * D.Δ.derivation (Fin.cast hr.symm i) (D.σ0 (f l)) := by
      unfold DerivationDatum.action
      rw [Finset.mul_sum]
      rw [← (finCongr hr).sum_comp]
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      simp only [ζ, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      ring
    have h2 := hc0 (k, l)
    simp only [Xd, mul_sub, sub_eq_zero] at h2
    rw [h1, h2, hc_def]; ring

  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A) := Matrix.of fun i j => pderiv j (f i)
  let η0 : Fin n → Fin D.Δ.rank → D.M := fun i i' => ∑ k, D.σ0 (J.adjugate k i) * ζ k i'
  have hη0 : ∀ i l, D.Δ.action (η0 i) (D.σ0 (f l)) = c * D.σ0 (if l = i then J.det else 0) := by
    intro i l
    rw [act_sum_mul]
    simp_rw [hζ]
    have h := congrFun (congrFun (Matrix.mul_adjugate J) l) i
    rw [Matrix.mul_apply] at h
    simp only [J, Matrix.of_apply] at h
    have h' : ∑ k, pderiv k (f l) * J.adjugate k i = if l = i then J.det else 0 := by
      rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← h', RingHom.map_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul]; ring

  have hfq : ∀ l, D.σ0 (f l) ∈ q := fun l => by
    have : f l ∈ q.comap D.σ0 := by rw [hq0]; exact hf l
    exact this
  choose u hu hux using fun l => hRu (D.σ0 (f l)) (hfq l)
  let x : Fin n → D.M := fun l => u l * D.σ0 (f l)
  let Am : Matrix (Fin n) (Fin n) D.M := Matrix.of fun i l => D.Δ.action (η0 i) (x l)
  let η : Fin n → Fin D.Δ.rank → D.M := fun i i' => ∑ k, Am.adjugate i k * η0 k i'
  have hηx : ∀ i l, D.Δ.action (η i) (x l) = if i = l then Am.det else 0 := by
    intro i l
    rw [act_sum_mul]
    have h := congrFun (congrFun (Matrix.adjugate_mul Am) i) l
    rw [Matrix.mul_apply] at h
    simp only [Am, Matrix.of_apply] at h
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hAπ : Am.map D.π = Matrix.diagonal (fun i => D.π (u i) * (D.π c * jB (aeval b J.det))) := by
    ext i l
    simp only [Matrix.map_apply, Am, Matrix.of_apply, x, Matrix.diagonal_apply]
    have h0 : D.π (D.σ0 (f l)) = 0 := by
      rw [hπσ', show aeval b (f l) = 0 from RingHom.mem_ker.mp (hf l), map_zero]
    rw [TypeZero.act_mul_right, hη0, map_add, map_mul D.π (D.σ0 (f l)), h0, zero_mul, add_zero]
    by_cases h : i = l
    · subst h; rw [if_pos rfl, if_pos rfl, map_mul, map_mul, hπσ']
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  have hdetJ : jB (aeval b J.det) ≠ 0 := by
    rw [map_ne_zero_iff _ hjB]; exact fun h => hdet (RingHom.mem_ker.mpr h)
  have hAdet : Am.det ∉ q := by
    intro h
    rw [RingHom.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply, hAπ, Matrix.det_diagonal] at h
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero (hu i) (mul_ne_zero hcπ hdetJ)) h

  let U : D.M := ∏ l, u l
  have hU : U ∉ q := by
    intro h
    rw [RingHom.mem_ker, map_prod] at h
    exact Finset.prod_ne_zero_iff.mpr (fun l _ => hu l) h
  have hUspan : ∀ z ∈ Ideal.span (Set.range (fun l => D.σ0 (f l))),
      U * z ∈ Ideal.span (Set.range x) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      rw [show U = (∏ k ∈ Finset.univ.erase l, u k) * u l from
        (Finset.prod_erase_mul _ _ (Finset.mem_univ l)).symm, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
    | zero => rw [mul_zero]; exact Ideal.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Ideal.add_mem _ hy hz
    | smul a y _ hy => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hy
  refine inv_eq_replicate_of_contacts ContactIndependence.invariantIndependentOfContacts D.Δ hdat q hq hRk n x hux η
    (fun i l hl => by rw [hηx, if_neg (Ne.symm hl)]) (fun i => by rw [hηx, if_pos rfl]; exact hAdet) ?_
  intro y hy
  obtain ⟨u', hu', hu'y⟩ := hgen' y hy
  refine ⟨U * u', fun h => (hq.mem_or_mem h).elim hU hu', ?_⟩
  rw [mul_assoc]; exact hUspan _ hu'y

theorem stageInvAllOnes : StageInvAllOnes.{u, v} := stageInvAllOnes_of_existsJacobianGenerators existsJacobianGenerators

end Foliation.AllRanks.Global.Stages

end
