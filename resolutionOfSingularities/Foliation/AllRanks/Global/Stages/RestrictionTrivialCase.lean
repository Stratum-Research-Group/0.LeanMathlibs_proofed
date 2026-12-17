import Foliation.AllRanks.Global.Stages.DatumActionBaseChange

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Polynomial

theorem sum_smul_mem_and_map_sum {M M' : Type*} [CommRing M] [CommRing M'] {r r' : ℕ} (G : Set (Fin r → M))
    (π : M →+* M') (ρ : (Fin r → M) → (Fin r' → M'))
    (hG0 : (0 : Fin r → M) ∈ G) (hGadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G)
    (hGsmul : ∀ (f : M), ∀ a ∈ G, f • a ∈ G)
    (hsemi : ∀ η ∈ G, ∀ ζ ∈ G, ∀ f : M, ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    {ι : Type*} (s : Finset ι) (c : ι → M) (a : ι → Fin r → M) (ha : ∀ i ∈ s, a i ∈ G) :
    (∑ i ∈ s, c i • a i) ∈ G ∧ ρ (∑ i ∈ s, c i • a i) = ∑ i ∈ s, π (c i) • ρ (a i) := by
  classical
  have hρ0 : ρ 0 = 0 := by
    have h := hsemi 0 hG0 0 hG0 1
    simpa using h
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hG0, hρ0⟩
  | insert j s hj ih =>
    have ih' := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨hGadd _ (hGsmul _ _ haj) _ ih'.1, by rw [hsemi _ haj _ ih'.1, ih'.2]⟩

theorem isRestriction_baseChange {M M' M1 M1' : Type*} [CommRing M] [CommRing M'] [CommRing M1] [CommRing M1']
    (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M) (Δ' : DerivationDatum M') (π : M →+* M')
    (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))
    (hD : Δ.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ)
    (al : M →+* M1) (al' : M' →+* M1') (φ : M1 →+* M1')
    (hφal : ∀ f, φ (al f) = al' (π f)) (hφs : Function.Surjective φ)
    (hφk : RingHom.ker φ = Ideal.span {al x})
    (D1 : Fin Δ.rank → IntDerivation M1) (D1' : Fin Δ'.rank → IntDerivation M1')
    (hc1 : Δ.CompatibleDerivations al D1) (hc1' : Δ'.CompatibleDerivations al' D1')
    (huniq : ∀ d : M1 → M1', (∀ a b, d (a + b) = d a + d b) →
      (∀ a b, d (a * b) = φ a * d b + φ b * d a) → (∀ f, d (al f) = 0) → ∀ m, d m = 0)
    (N : ℕ) (b : ℕ → M1) (hspan : ∀ m : M1, ∃ c : ℕ → M, m = ∑ k ∈ Finset.range N, al (c k) * b k)
    (hind : ∀ c : ℕ → M', ∑ k ∈ Finset.range N, al' (c k) * φ (b k) = 0 → ∀ k < N, c k = 0) :
    ∃ ρ1 : (Fin Δ.rank → M1) → (Fin Δ'.rank → M1'),
      IsRestrictionDatum (baseChangeDatum Δ al D1) (al x) (fun i => al (Y i)) (baseChangeDatum Δ' al' D1') φ ρ1 := by
  classical
  obtain ⟨hxR, hYx, hsurj, hker, honto, hsemi, hkerρ, hactρ, hbrkρ, hR⟩ := hres
  have hπx : π x = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl

  have hρsum := sum_smul_mem_and_map_sum (Δ.fieldsVanishingOn [x]) π ρ (DerivationDatum.zero_mem_G_singleton Δ x) (fun a ha b hb => DerivationDatum.add_mem_G_singleton Δ x a b ha hb)
    (fun f a ha => DerivationDatum.smul_mem_G_singleton Δ x f a ha) hsemi (ι := Fin Δ.rank)
  let ε : Fin Δ.rank → Fin Δ.rank → M := fun i => Pi.single i 1 - Δ.derivation i x • Y
  have hεG : ∀ i, ε i ∈ Δ.fieldsVanishingOn [x] := by
    intro i
    rw [DerivationDatum.mem_G_singleton_iff]
    simp only [ε, DerivationDatum.sub_act, DerivationDatum.act_single_one, DerivationDatum.smul_act, hYx, mul_one, sub_self]
  have hρε : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ρ ξ = ∑ i, π (ξ i) • ρ (ε i) := by
    intro ξ hξ
    have e := DerivationDatum.eq_sum_smul_of_act_eq_zero Δ x Y ξ ((DerivationDatum.mem_G_singleton_iff Δ x ξ).1 hξ)
    conv_lhs => rw [e]
    exact (hρsum Finset.univ (fun i => ξ i) ε (fun i _ => hεG i)).2

  have hY1 : (baseChangeDatum Δ al D1).action (fun i => al (Y i)) (al x) = 1 := by
    rw [baseChangeDatum_act Δ al D1 hc1, hYx, _root_.map_one]
  have hε1 : ∀ i, (Pi.single i 1 - (baseChangeDatum Δ al D1).derivation i (al x) • (fun k => al (Y k)) :
      Fin Δ.rank → M1) = fun k => al (ε i k) := by
    intro i
    funext k
    simp only [ε, hc1 i x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sub, _root_.map_mul,
      Pi.single_apply]
    split_ifs <;> simp
  have hdec1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = ∑ i, η i • (fun k => al (ε i k)) := by
    intro η hη
    have e := DerivationDatum.eq_sum_smul_of_act_eq_zero (baseChangeDatum Δ al D1) (al x) (fun i => al (Y i)) η
      ((DerivationDatum.mem_G_singleton_iff _ _ η).1 hη)
    simpa only [hε1] using e
  have hG1alg : ∀ ξ ∈ Δ.fieldsVanishingOn [x], (fun i => al (ξ i)) ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x] := by
    intro ξ hξ
    rw [DerivationDatum.mem_G_singleton_iff, baseChangeDatum_act Δ al D1 hc1, (DerivationDatum.mem_G_singleton_iff Δ x ξ).1 hξ, _root_.map_zero]

  let ρ1 : (Fin Δ.rank → M1) → (Fin Δ'.rank → M1') := fun η j => ∑ i, φ (η i) * al' (ρ (ε i) j)
  have hρ1 : ∀ η, ρ1 η = ∑ i, φ (η i) • (fun j => al' (ρ (ε i) j)) := by
    intro η; funext j; simp only [ρ1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hρ1lin : ∀ (f : M1) η ζ, ρ1 (f • η + ζ) = φ f • ρ1 η + ρ1 ζ := by
    intro f η ζ; funext j
    simp only [ρ1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.map_add, _root_.map_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hρ1add : ∀ η ζ, ρ1 (η + ζ) = ρ1 η + ρ1 ζ := fun η ζ => by simpa using hρ1lin 1 η ζ
  have hρ1smul : ∀ (f : M1) η, ρ1 (f • η) = φ f • ρ1 η := by
    intro f η; funext j
    simp only [ρ1, Pi.smul_apply, smul_eq_mul, _root_.map_mul, Finset.mul_sum, mul_assoc]
  have hρ1zero : ρ1 0 = 0 := by funext j; simp [ρ1]
  have hρ1sub : ∀ η ζ, ρ1 (η - ζ) = ρ1 η - ρ1 ζ := by
    intro η ζ; funext j
    simp only [ρ1, Pi.sub_apply, _root_.map_sub, sub_mul, Finset.sum_sub_distrib]
  have hρ1sum : ∀ {ι : Type} (s : Finset ι) (g : ι → M1) (v : ι → Fin Δ.rank → M1),
      ρ1 (∑ t ∈ s, g t • v t) = ∑ t ∈ s, φ (g t) • ρ1 (v t) := by
    intro ι s g v
    induction s using Finset.induction_on with
    | empty => simp [hρ1zero]
    | insert t s ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, hρ1add, hρ1smul, ih]
  have hρ1alg : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ρ1 (fun i => al (ξ i)) = fun j => al' (ρ ξ j) := by
    intro ξ hξ; funext j
    rw [hρε ξ hξ]
    simp only [ρ1, hφal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul]

  have hK : ∀ ξ ∈ Δ.fieldsVanishingOn [x], ∀ f, (baseChangeDatum Δ' al' D1').action (fun j => al' (ρ ξ j)) (φ f) =
      φ ((baseChangeDatum Δ al D1).action (fun i => al (ξ i)) f) := by
    intro ξ hξ f
    have h := huniq (fun f => (baseChangeDatum Δ' al' D1').action (fun j => al' (ρ ξ j)) (φ f) -
      φ ((baseChangeDatum Δ al D1).action (fun i => al (ξ i)) f)) ?_ ?_ ?_ f
    · exact sub_eq_zero.mp h
    · intro a b; simp only [_root_.map_add, Foliation.AllRanks.Global.Stages.derivationDatum_action_add]; ring
    · intro a b; simp only [_root_.map_mul, Foliation.AllRanks.Global.Stages.derivationDatum_action_mul, _root_.map_add]; ring
    · intro a
      simp only [hφal, baseChangeDatum_act Δ' al' D1' hc1', baseChangeDatum_act Δ al D1 hc1, hactρ ξ hξ, sub_self]
  have hL7 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ f,
      (baseChangeDatum Δ' al' D1').action (ρ1 η) (φ f) = φ ((baseChangeDatum Δ al D1).action η f) := by
    intro η hη f
    have e := hdec1 η hη
    rw [hρ1 η]
    conv_rhs => rw [e]
    rw [DerivationDatum.sum_act, DerivationDatum.sum_act, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DerivationDatum.smul_act, DerivationDatum.smul_act, _root_.map_mul, hK (ε i) (hεG i) f]

  have hbase : ∀ i j, ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) (fun k => al (ε j k))) =
      (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 (fun k => al (ε j k))) := by
    intro i j
    rw [baseChangeDatum_brk Δ al D1 hc1, hρ1alg _ (DerivationDatum.brk_mem_G_singleton Δ hD x _ _ (hεG i) (hεG j)), hρ1alg _ (hεG i),
      hρ1alg _ (hεG j), baseChangeDatum_brk Δ' al' D1' hc1', hbrkρ _ (hεG i) _ (hεG j)]
  have hright : ∀ a ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ z, ∀ f : M1,
      ρ1 ((baseChangeDatum Δ al D1).bracket a z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 z) →
      ρ1 ((baseChangeDatum Δ al D1).bracket a (f • z)) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 (f • z)) := by
    intro a ha z f h
    rw [DerivationDatum.brk_smul_right, hρ1add, hρ1smul, hρ1smul, hρ1smul, h, DerivationDatum.brk_smul_right, hL7 a ha f]
  have hleft : ∀ z ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ a, ∀ f : M1,
      ρ1 ((baseChangeDatum Δ al D1).bracket a z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 z) →
      ρ1 ((baseChangeDatum Δ al D1).bracket (f • a) z) = (baseChangeDatum Δ' al' D1').bracket (ρ1 (f • a)) (ρ1 z) := by
    intro z hz a f h
    rw [DerivationDatum.brk_smul_left, hρ1sub, hρ1smul, hρ1smul, hρ1smul, h, DerivationDatum.brk_smul_left, hL7 z hz f]
  have hbrk1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ∀ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      ρ1 ((baseChangeDatum Δ al D1).bracket η ζ) = (baseChangeDatum Δ' al' D1').bracket (ρ1 η) (ρ1 ζ) := by
    intro η hη ζ hζ
    have hi : ∀ i, ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) ζ) =
        (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 ζ) := by
      intro i
      rw [hdec1 ζ hζ]
      refine Finset.sum_induction _ (fun z => ρ1 ((baseChangeDatum Δ al D1).bracket (fun k => al (ε i k)) z) =
        (baseChangeDatum Δ' al' D1').bracket (ρ1 (fun k => al (ε i k))) (ρ1 z)) ?_ ?_ ?_
      · intro z w hz hw
        rw [DerivationDatum.brk_add_right, hρ1add, hρ1add, hz, hw, DerivationDatum.brk_add_right]
      · rw [DerivationDatum.brk_zero, hρ1zero, DerivationDatum.brk_zero]
      · intro j _
        exact hright _ (hG1alg _ (hεG i)) _ _ (hbase i j)
    rw [hdec1 η hη]
    refine Finset.sum_induction _ (fun a => ρ1 ((baseChangeDatum Δ al D1).bracket a ζ) =
      (baseChangeDatum Δ' al' D1').bracket (ρ1 a) (ρ1 ζ)) ?_ ?_ ?_
    · intro a a' ha ha'
      rw [DerivationDatum.brk_add_left, hρ1add, hρ1add, ha, ha', DerivationDatum.brk_add_left]
    · rw [DerivationDatum.zero_brk, hρ1zero, DerivationDatum.zero_brk]
    · intro i _
      exact hleft _ hζ _ _ (hi i)

  have honto1 : ∀ η' : Fin Δ'.rank → M1', ∃ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], ρ1 η = η' := by
    intro η'
    choose ζ hζG hζ using fun j : Fin Δ'.rank => honto (Pi.single j 1)
    choose g hg using fun j : Fin Δ'.rank => hφs (η' j)
    refine ⟨∑ j, g j • (fun i => al (ζ j i)),
      DerivationDatum.sum_smul_mem_G_singleton _ _ _ _ _ fun j _ => hG1alg _ (hζG j), ?_⟩
    rw [hρ1sum]
    funext k
    simp only [hρ1alg _ (hζG _), hζ, hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    simp

  have hker1 : ∀ η ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x],
      ρ1 η = 0 ↔ ∃ ζ ∈ (baseChangeDatum Δ al D1).fieldsVanishingOn [al x], η = al x • ζ := by
    intro η hη
    constructor
    · intro h0
      choose c hc using fun i => hspan (η i)
      let ξ : ℕ → Fin Δ.rank → M := fun k => ∑ i, c i k • ε i
      have hξG : ∀ k, ξ k ∈ Δ.fieldsVanishingOn [x] := fun k => DerivationDatum.sum_smul_mem_G_singleton Δ x _ _ _ fun i _ => hεG i
      have hηξ : η = ∑ k ∈ Finset.range N, b k • (fun m => al (ξ k m)) := by
        conv_lhs => rw [hdec1 η hη]
        funext m
        simp only [ξ, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      have hρξ : ∀ k < N, ρ (ξ k) = 0 := by
        intro k hk
        funext j
        have hj : ∑ k ∈ Finset.range N, al' (ρ (ξ k) j) * φ (b k) = 0 := by
          have h1 := congrFun h0 j
          rw [hηξ, hρ1sum] at h1
          simp only [hρ1alg _ (hξG _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at h1
          rw [← h1]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        exact hind (fun k => ρ (ξ k) j) hj k hk
      have hz : ∀ k ∈ Finset.range N, ∃ z, z ∈ Δ.fieldsVanishingOn [x] ∧ ξ k = x • z := by
        intro k hk
        obtain ⟨z, hzG, hz⟩ := (hkerρ (ξ k) (hξG k)).1 (hρξ k (Finset.mem_range.1 hk))
        exact ⟨z, hzG, hz⟩
      choose! z hzG hzx using hz
      refine ⟨∑ k ∈ Finset.range N, b k • (fun m => al (z k m)),
        DerivationDatum.sum_smul_mem_G_singleton _ _ _ _ _ fun k hk => hG1alg _ (hzG k hk), ?_⟩
      rw [hηξ]
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hzx k hk]
      simp only [Pi.smul_apply, smul_eq_mul, _root_.map_mul]
      ring
    · rintro ⟨ζ, -, rfl⟩
      rw [hρ1smul, hφal, hπx, _root_.map_zero, zero_smul]
  refine ⟨ρ1, Ideal.mem_map_of_mem _ hxR, hY1, hφs, hφk, honto1,
    fun η _ ζ _ f => hρ1lin f η ζ, hker1, hL7, hbrk1, ?_⟩
  show Ideal.map al' Δ'.ideal = Ideal.map φ (Ideal.map al Δ.ideal)
  rw [hR, Ideal.map_map, Ideal.map_map]
  congr 1
  exact (RingHom.ext hφal).symm

theorem unitRootExtensionRestriction : UnitRootExtensionRestriction := by
  intro M M' _ _ Δ x Y Δ' π ρ n hD hD' hres hn F hF
  obtain ⟨hφs, hφk⟩ := adjoinNthRootMap_surjective_and_ker_eq_span π x hres.2.2.1 hres.2.2.2.1 n F
  refine ⟨adjoinNthRootMap π n F, adjoinNthRootMap_adjoinedRoot π n F, adjoinNthRootMap_algebraMap π n F, hφs, hφk, ?_⟩
  intro D1 D1' hc1 hc1'
  refine isRestriction_baseChange Δ x Y Δ' π ρ hD hres _ _ (adjoinNthRootMap π n F) (adjoinNthRootMap_algebraMap π n F) hφs hφk D1 D1' hc1 hc1'
    ?_ n (fun k => adjoinedRoot n F ^ k) (exists_eq_sum_pow_adjoinedRoot n F hn) ?_
  · intro d hadd hmul hM
    refine Foliation.AllRanks.Global.Stages.rootAdjoinedRing_leibniz_eq_zero n F hn (adjoinNthRootMap π n F) d hadd hmul hM ?_
    rw [adjoinNthRootMap_adjoinedRoot]
    refine IsUnit.mul ?_ ((Foliation.AllRanks.Global.Stages.isUnit_adjoinedRoot n (π F) (hF.map π) hn).pow _)
    rw [← _root_.map_natCast (algebraMap M' (RootAdjoinedRing n (π F)))]
    exact (hD'.2.1 n (by omega)).map _
  · intro c hc
    refine coeff_eq_zero_of_sum_pow_adjoinedRoot_eq_zero n (π F) hn c ?_
    rw [← hc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_pow, adjoinNthRootMap_adjoinedRoot]

end Foliation.AllRanks.Global.Stages

end
