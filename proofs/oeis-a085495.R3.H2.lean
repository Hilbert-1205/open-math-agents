import OMAReductions.R_oeis_a085495_R3

-- Credit: @Hilbert-1205
-- Rational splitting via maximal normal subgroups with nonzero fixed space.
namespace Split495
open Matrix Module

section Blocks

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℚ V]
variable (R : Γ →* (V ≃ₗ[ℚ] V))

noncomputable def shift (g : Γ) : Submodule ℚ V ≃o Submodule ℚ V :=
  Submodule.orderIsoMapComap (R g)

lemma shift_mul (g h : Γ) (W : Submodule ℚ V) :
    shift R (g*h) W = shift R g (shift R h W) := by
  change W.map (R (g*h)).toLinearMap = (W.map (R h).toLinearMap).map (R g).toLinearMap
  rw [map_mul, ← Submodule.map_comp]
  rfl

@[simp] lemma shift_one (W : Submodule ℚ V) : shift R 1 W = W := by
  change W.map (R 1).toLinearMap = W
  rw [map_one]
  exact Submodule.map_id W

def translates (W : Submodule ℚ V) := Set.range fun g => shift R g W

def freeBlock (W : Submodule ℚ V) : Prop :=
  W ≠ ⊥ ∧ Disjoint W (sSup (translates R W \ {W}))

lemma all_disjoint {W : Submodule ℚ V} (hw : freeBlock R W)
    {T : Submodule ℚ V} (ht : T ∈ translates R W) :
    Disjoint T (sSup (translates R W \ {T})) := by
  obtain ⟨g,rfl⟩ := ht
  have h : Disjoint (shift R g W) (shift R g (sSup (translates R W \ {W}))) :=
    Submodule.disjoint_map (R g).injective hw.2
  apply h.mono_right
  apply sSup_le
  rintro _ ⟨⟨k,rfl⟩,ne⟩
  have eq : shift R g (shift R (g⁻¹*k) W) = shift R k W := by rw [← shift_mul, mul_inv_cancel_left]
  change shift R k W ≤ _
  rw [← eq]
  apply (shift R g).monotone
  apply le_sSup
  refine ⟨⟨g⁻¹*k,rfl⟩, fun bad => ne ?_⟩
  change shift R (g⁻¹*k) W = W at bad
  rw [bad] at eq
  exact eq.symm

variable [Finite Γ] [FiniteDimensional ℚ V]

lemma stable_complement (W : Submodule ℚ V) (st : ∀ g, shift R g W = W) :
    ∃ U : Submodule ℚ V, IsCompl W U ∧ ∀ g, shift R g U = U := by
  classical
  let _ := Fintype.ofFinite Γ
  have stable (g : Γ) (x : V) (h : x ∈ W) : R g x ∈ W := by
    have mem : R g x ∈ shift R g W := ⟨x,h,rfl⟩
    rwa [st] at mem
  let p : V →ₗ[ℚ] V := W.subtype.comp W.subtype.leftInverse
  have pfix (x : V) (hx : x ∈ W) : p x = x := by
    have eq := LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨x,hx⟩ : W)
    exact congrArg W.subtype eq
  let f (g : Γ) := (R g⁻¹).toLinearMap.comp (p.comp (R g).toLinearMap)
  let F := ∑ g : Γ, f g
  have val (x : V) : F x = ∑ g : Γ, R g⁻¹ (p (R g x)) := by
    simp [F,f,LinearMap.sum_apply]
  have ran (x : V) : F x ∈ W := by
    rw [val]
    exact W.sum_mem fun g _ => stable _ _ (W.subtype.leftInverse (R g x)).property
  have onW (x : V) (hx : x ∈ W) : F x = (Fintype.card Γ : ℚ) • x := by
    rw [val]
    have eq (g : Γ) : R g⁻¹ (p (R g x)) = x := by
      rw [pfix _ (stable _ _ hx), ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    simp only [eq,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have commute (g : Γ) (x : V) : F (R g x) = R g (F x) := by
    rw [val, val, ← Equiv.sum_comp (Equiv.mulRight g) (fun k => R k⁻¹ (p (R k x))), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change R k⁻¹ (p (R k (R g x))) = R g (R (k*g)⁻¹ (p (R (k*g) x)))
    rw [← LinearEquiv.mul_apply (R g), ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, map_mul,
      LinearEquiv.mul_apply]
  let r := (Fintype.card Γ : ℚ)⁻¹ • F.codRestrict W ran
  have hproj : ∀ x : W, r x = x := by
    intro x
    apply Subtype.ext
    change (Fintype.card Γ : ℚ)⁻¹ • F x = x.val
    rw [onW _ x.property, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have hker : LinearMap.ker r = LinearMap.ker F := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.val_inj]
    change (Fintype.card Γ : ℚ)⁻¹ • F x = (0 : V) ↔ _
    simp [Fintype.card_ne_zero]
  refine ⟨LinearMap.ker F, hker ▸ LinearMap.isCompl_of_proj hproj, fun g => ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq _ ((R g).submoduleMap _).finrank_eq.symm
  rintro _ ⟨x,hx,rfl⟩
  change F (R g x) = 0
  rw [commute, show F x = 0 from hx, map_zero]


end Blocks

section Fixed
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℚ V]
variable (R : Γ →* (V ≃ₗ[ℚ] V)) {N : Subgroup Γ}

def fixedSpace (L : Subgroup N) : Submodule ℚ V where
  carrier := {x | ∀ k ∈ L, R k.val x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy k hk => by rw [map_add,hx k hk,hy k hk]
  smul_mem' := fun c _ hx k hk => by rw [map_smul,hx k hk]

lemma fixed_stable (L : Subgroup N) [L.Normal] (k : N) (v : V)
    (hv : v ∈ fixedSpace R L) : R k.val v ∈ fixedSpace R L := by
  intro y hy
  have eq := hv (k⁻¹*y*k) (Subgroup.Normal.conj_mem (inferInstance : L.Normal) y hy k⁻¹ |>
    fun h => by simpa using h)
  change R y.val (R k.val v) = R k.val v
  calc
    _ = R k.val (R (k⁻¹*y*k).val v) := by
      rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
          ← Subgroup.coe_mul,← Subgroup.coe_mul,← mul_assoc k,mul_inv_cancel_left]
    _ = _ := by rw [eq]

lemma fixed_transport [N.Normal] (L : Subgroup N) (g : Γ) :
    shift R g (fixedSpace R L) ≤
    fixedSpace R (L.map (MulAut.conjNormal g).toMonoidHom) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨k,hk,rfl⟩
  change R (MulAut.conjNormal g k).val (R g v) = R g v
  rw [MulAut.conjNormal_apply,← LinearEquiv.mul_apply,← map_mul, inv_mul_cancel_right,
      map_mul,LinearEquiv.mul_apply,show R k.val v = v from hv k hk]

lemma fixed_block [Finite Γ] [FiniteDimensional ℚ V] [N.Normal]
    (faith : Function.Injective R)
    (L : Subgroup N) (hl : L.Normal) (ne : L ≠ ⊥) (hfix : fixedSpace R L ≠ ⊥) :
    ∃ W, freeBlock R W ∧ W ≠ ⊤ := by
  classical
  let S := {A : Subgroup N | A.Normal ∧ L ≤ A ∧ fixedSpace R A ≠ ⊥}
  obtain ⟨A,ha,maxA⟩ := (Set.toFinite S).exists_maximal ⟨L,hl,le_rfl,hfix⟩
  obtain ⟨norm,la,nz⟩ := ha
  let W := fixedSpace R A
  have proper : W ≠ ⊤ := by
    intro top
    apply ne
    apply eq_bot_iff.mpr
    intro k hk
    change k = 1
    apply Subtype.ext
    apply faith
    rw [Subgroup.coe_one, map_one]
    apply LinearEquiv.ext
    intro v
    have hv : v ∈ W := by rw [top]; exact Submodule.mem_top
    exact hv k (la hk)
  have sep (g : Γ) (hg : shift R g W ≠ W) : Disjoint W (shift R g W) := by
    let B := A.map (MulAut.conjNormal g).toMonoidHom
    have bn : B.Normal := norm.map _ (MulAut.conjNormal g).surjective
    have sub : shift R g W ≤ fixedSpace R B := fixed_transport R A g
    apply Submodule.disjoint_def.mpr
    intro v hv hu
    by_contra nv
    have hsup : fixedSpace R (A ⊔ B) ≠ ⊥ := by
      intro hbot
      apply nv
      change v ∈ (⊥ : Submodule ℚ V)
      rw [← hbot]
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply,
        show R b.val v = v from sub hu b hb]
      exact hv a ha
    have ba : B ≤ A := le_sup_right.trans (maxA ⟨inferInstance,la.trans le_sup_left,hsup⟩ le_sup_left)
    have eq : B = A := by
      apply SetLike.coe_injective
      apply Set.eq_of_subset_of_ncard_le ba
      rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
      exact (Subgroup.card_map_of_injective (K := A) (MulAut.conjNormal g).injective).ge
    rw [eq] at sub
    exact hg (Submodule.eq_of_le_of_finrank_eq sub ((R g).submoduleMap W).finrank_eq.symm)
  let _ := Fintype.ofFinite A
  let F : V →ₗ[ℚ] V := ∑ k : A, (R k.val.val).toLinearMap
  have applyF (v : V) : F v = ∑ k : A, R k.val.val v := by simp [F,LinearMap.sum_apply]
  have image (v : V) : F v ∈ W := by
    intro k hk
    rw [applyF, map_sum]
    have h := Equiv.sum_comp (Equiv.mulLeft (⟨k,hk⟩ : A)) (fun u : A => R u.val.val v)
    change (∑ u : A, R (k * u.val).val v) = _ at h
    simpa only [Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply] using h
  have van : sSup (translates R W \ {W}) ≤ LinearMap.ker F := by
    apply sSup_le
    rintro _ ⟨⟨g,rfl⟩,ng⟩ v hv
    apply LinearMap.mem_ker.mpr
    apply Submodule.disjoint_def.mp (sep g ng) (F v) (image v)
    rw [applyF]
    apply Submodule.sum_mem
    intro k _
    obtain ⟨u,hu,rfl⟩ := hv
    let l : N := (MulAut.conjNormal g).symm k.val
    refine ⟨R l.val u,fixed_stable R A l u hu,?_⟩
    change R g (R l.val u) = R k.val.val (R g u)
    rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul]
    simp [l,mul_assoc]
  refine ⟨W,⟨nz,Submodule.disjoint_def.mpr ?_⟩,proper⟩
  intro v hv ht
  have h := LinearMap.mem_ker.mp (van ht)
  have ev (k : A) : R k.val.val v = v := hv k.val k.property
  rw [applyF] at h
  simp only [ev,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
end Fixed

section MainStructures

variable {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

abbrev AutQ (V : Type) [AddCommGroup V] [Module ℚ V] := V ≃ₗ[ℚ] V

def maxD (A : Subgroup (AutQ V)) : Prop :=
  Finite A ∧ (∀ a ∈ A, LinearMap.det a.toLinearMap = 1) ∧
    ∀ B : Subgroup (AutQ V), Finite B → A ≤ B → B ≤ A

noncomputable def matAut (n : ℕ) : GL (Fin n) ℚ ≃* AutQ (Fin n → ℚ) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

noncomputable def transfer (e : V ≃ₗ[ℚ] U) : AutQ V ≃* AutQ U where
  toFun a := (e.symm.trans a).trans e
  invFun b := (e.trans b).trans e.symm
  left_inv := by intro a; ext x; simp
  right_inv := by intro b; ext x; simp
  map_mul' := by intro a b; ext x; simp

lemma transfer_det (e : V ≃ₗ[ℚ] U) (a : AutQ V) :
    LinearMap.det (transfer e a).toLinearMap = LinearMap.det a.toLinearMap :=
  LinearMap.det_conj _ _

lemma mat_det (n : ℕ) (a : GL (Fin n) ℚ) :
    LinearMap.det (matAut n a).toLinearMap = (Matrix.GeneralLinearGroup.det a).val :=
  LinearMap.det_toLin' a.val

lemma finite_image {D E : Type} [Group D] [Group E] (J : Subgroup D) [Finite J]
    {f : D →* E} (hf : Function.Injective f) : Finite (J.map f) :=
  Finite.of_equiv J (J.equivMapOfInjective f hf).toEquiv

lemma realize {n : ℕ} (G : Subgroup (GL (Fin n) ℚ))
    (hd : ∀ x : G, Matrix.GeneralLinearGroup.det x.val = 1)
    (hm : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K)
    (e : V ≃ₗ[ℚ] (Fin n → ℚ)) (A : Subgroup (AutQ V)) (fa : Finite A)
    (cover : ∀ g : G, ∃ a ∈ A, ∀ v, g.val.val *ᵥ e v = e (a v)) :
    maxD A ∧ Nat.card G = Nat.card A := by
  let F := ((transfer e).trans (matAut n).symm).toMonoidHom
  have inj : Function.Injective F := ((transfer e).trans (matAut n).symm).injective
  have sub : G ≤ A.map F := by
    intro g hg
    obtain ⟨a,ha,h⟩ := cover ⟨g,hg⟩
    refine ⟨a,ha,?_⟩
    apply (matAut n).injective
    change matAut n ((matAut n).symm (transfer e a)) = _
    rw [MulEquiv.apply_symm_apply]
    apply LinearEquiv.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (a (e.symm (e y))) = g.val *ᵥ e y
    rw [LinearEquiv.symm_apply_apply]
    exact (h y).symm
  have eq : G = A.map F := le_antisymm sub (by
    by_contra bad
    exact hm _ (finite_image A inj) (lt_of_le_not_ge sub bad))
  refine ⟨⟨fa,?_,?_⟩,(congrArg (fun L : Subgroup (GL (Fin n) ℚ) => Nat.card L) eq).trans ?_⟩
  · intro a ha
    have det := hd ⟨F a,by rw [eq]; exact ⟨a,ha,rfl⟩⟩
    have det' := mat_det n (F a)
    rw [show Matrix.GeneralLinearGroup.det (F a) = 1 from det] at det'
    change LinearMap.det (matAut n ((matAut n).symm (transfer e a))).toLinearMap = _ at det'
    rwa [MulEquiv.apply_symm_apply,transfer_det] at det'
  · intro B fb le
    have ge : G = B.map F := by
      have incl := sub.trans (Subgroup.map_mono le)
      exact le_antisymm incl (by
        by_contra bad
        exact hm _ (finite_image B inj) (lt_of_le_not_ge incl bad))
    exact (Subgroup.map_injective inj (ge.symm.trans eq)).le
  · exact Subgroup.card_map_of_injective inj

lemma coordinates [FiniteDimensional ℚ V] {A : Subgroup (AutQ V)} (ha : maxD A) :
    ∃ B : Subgroup (GL (Fin (finrank ℚ V)) ℚ), Finite B ∧
      (∀ x : B, Matrix.GeneralLinearGroup.det x.val = 1) ∧
      (∀ L : Subgroup (GL (Fin (finrank ℚ V)) ℚ), Finite L → ¬ B < L) ∧
      Nat.card B = Nat.card A := by
  let d := finrank ℚ V
  let e : (Fin d → ℚ) ≃ₗ[ℚ] V := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let F := (matAut d).trans (transfer e)
  obtain ⟨fa,det,ma⟩ := ha
  let B := A.map F.symm.toMonoidHom
  have mem (b : GL (Fin d) ℚ) : b ∈ B ↔ F b ∈ A := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · intro hb
      exact ⟨_,hb,F.symm_apply_apply b⟩
  refine ⟨B,finite_image A (f := F.symm.toMonoidHom) F.symm.injective,?_,?_,Subgroup.card_map_of_injective F.symm.injective⟩
  · intro b
    apply Units.ext
    have h := det _ ((mem b.val).mp b.property)
    change LinearMap.det (transfer e (matAut d b.val)).toLinearMap = 1 at h
    rwa [transfer_det,mat_det] at h
  · intro L fl lt
    apply lt.not_ge
    intro x hx
    apply (mem x).mpr
    apply ma (L.map F.toMonoidHom) (finite_image L F.injective) _ (show F x ∈ L.map F.toMonoidHom from ⟨x,hx,rfl⟩)
    intro y hy
    exact ⟨_,lt.le (show F.symm y ∈ B from ⟨y,hy,rfl⟩),F.apply_symm_apply y⟩

noncomputable def direct : (AutQ V × AutQ U) →* AutQ (V × U) where
  toFun a := LinearEquiv.prodCongr a.1 a.2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma direct_inj : Function.Injective (direct (V := V) (U := U)) := by
  intro a b h
  apply Prod.ext
  · exact LinearEquiv.ext fun x => congrArg (fun f : AutQ (V × U) => (f (x,0)).1) h
  · exact LinearEquiv.ext fun x => congrArg (fun f : AutQ (V × U) => (f (0,x)).2) h

lemma direct_finite (A : Subgroup (AutQ V)) (B : Subgroup (AutQ U)) [Finite A] [Finite B] :
    Finite ((A.prod B).map direct) := by
  have : Finite (A.prod B) := Finite.of_equiv _ (A.prodEquiv B).symm.toEquiv
  exact finite_image _ direct_inj

lemma direct_factors [FiniteDimensional ℚ V] [FiniteDimensional ℚ U]
    (A : Subgroup (AutQ V)) (B : Subgroup (AutQ U)) [Finite A] [Finite B]
    (h : maxD ((A.prod B).map direct)) : maxD A ∧ maxD B ∧
      Nat.card ((A.prod B).map direct) = Nat.card A * Nat.card B := by
  obtain ⟨_,det,ma⟩ := h
  refine ⟨⟨inferInstance,?_,?_⟩,⟨inferInstance,?_,?_⟩,?_⟩
  · intro a ha
    have he := det _ ⟨(a,1),⟨ha,B.one_mem⟩,rfl⟩
    change LinearMap.det (a.toLinearMap.prodMap (LinearMap.id : U →ₗ[ℚ] U)) = (1 : ℚ) at he
    simpa [LinearMap.det_prodMap] using he
  · intro C fc ac x hx
    have inc : A.prod B ≤ C.prod B := fun _ h => ⟨ac h.1,h.2⟩
    have q := ma ((C.prod B).map direct) (direct_finite _ _) (Subgroup.map_mono inc)
    obtain ⟨y,hy,eq⟩ := q (show direct (x,(1 : AutQ U)) ∈ (C.prod B).map direct from
      ⟨_,⟨hx,B.one_mem⟩,rfl⟩)
    exact (show (x,(1 : AutQ U)) ∈ A.prod B from (direct_inj eq) ▸ hy).1
  · intro b hb
    have he := det _ ⟨(1,b),⟨A.one_mem,hb⟩,rfl⟩
    change LinearMap.det ((LinearMap.id : V →ₗ[ℚ] V).prodMap b.toLinearMap) = (1 : ℚ) at he
    simpa [LinearMap.det_prodMap] using he
  · intro C fc bc x hx
    have inc : A.prod B ≤ A.prod C := fun _ h => ⟨h.1,bc h.2⟩
    have q := ma ((A.prod C).map direct) (direct_finite _ _) (Subgroup.map_mono inc)
    obtain ⟨y,hy,eq⟩ := q (show direct ((1 : AutQ V),x) ∈ (A.prod C).map direct from
      ⟨_,⟨A.one_mem,hx⟩,rfl⟩)
    exact (show ((1 : AutQ V),x) ∈ A.prod B from (direct_inj eq) ▸ hy).2
  · rw [Subgroup.card_map_of_injective direct_inj,Nat.card_congr (A.prodEquiv B).toEquiv,Nat.card_prod]


section Wreath
variable {T : Type}

def wr (s : Equiv.Perm T) (D : T → AutQ V) : AutQ (T → V) where
  toFun x j := D j (x (s j))
  invFun y j := (D (s.symm j)).symm (y (s.symm j))
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

lemma wr_unique [Nontrivial V] {s r : Equiv.Perm T} {D E : T → AutQ V}
    (h : wr s D = wr r E) : D = E ∧ s = r := by
  have eq (j : T) (x : T → V) : D j (x (s j)) = E j (x (r j)) := congrArg (fun a => a x j) h
  constructor
  · exact funext fun j => LinearEquiv.ext fun v => eq j (fun _ => v)
  · classical
    apply Equiv.ext
    intro j
    by_contra hj
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have e := eq j (fun i => if s j = i then v else 0)
    simp [hj,hv] at e

def wreath (T : Type) (A : Subgroup (AutQ V)) : Subgroup (AutQ (T → V)) where
  carrier := {x | ∃ (D : T → AutQ V) (s : Equiv.Perm T), (∀ j, D j ∈ A) ∧ wr s D = x}
  one_mem' := ⟨fun _ => 1,1,fun _ => A.one_mem,LinearEquiv.ext fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨D,s,hD,rfl⟩ ⟨E,r,hE,rfl⟩
    exact ⟨fun i => D i * E (s i), r*s, fun _ => A.mul_mem (hD _) (hE _),
      LinearEquiv.ext fun _ => rfl⟩
  inv_mem' := by
    rintro _ ⟨D,s,hD,rfl⟩
    exact ⟨fun i => (D (s.symm i))⁻¹,s.symm,fun _ => A.inv_mem (hD _),
      LinearEquiv.ext fun _ => rfl⟩

lemma wreath_count [Finite T] [Nontrivial V] (A : Subgroup (AutQ V)) [Finite A] :
    Finite (wreath T A) ∧ Nat.card (wreath T A) =
      Nat.card A ^ Nat.card T * (Nat.card T).factorial := by
  let F : (T → A) × Equiv.Perm T → wreath T A :=
    fun a => ⟨wr a.2 (fun j => (a.1 j).val),_,_,fun i => (a.1 i).property,rfl⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨D,s⟩ ⟨E,r⟩ eq
      obtain ⟨df,sr⟩ := wr_unique (congrArg Subtype.val eq)
      exact Prod.ext (funext fun j => Subtype.ext (congrFun df j)) sr
    · rintro ⟨_,D,s,hD,rfl⟩
      exact ⟨⟨fun i => ⟨D i,hD i⟩,s⟩,Subtype.ext rfl⟩
  refine ⟨Finite.of_equiv _ (Equiv.ofBijective F bij),?_⟩
  rw [← Nat.card_eq_of_bijective F bij,Nat.card_prod,Nat.card_fun,Nat.card_perm]

lemma wreath_factor [Fintype T] [Nonempty T] [Nontrivial V] [FiniteDimensional ℚ V]
    (A : Subgroup (AutQ V)) [Finite A] (h : maxD (wreath T A)) : maxD A := by
  classical
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨_,det,ma⟩ := h
  refine ⟨inferInstance,?_,?_⟩
  · intro a ha
    let D : T → AutQ V := fun j => if j = i then a else 1
    have hD (j) : D j ∈ A := by unfold D; split <;> simp [ha]
    have hv := det (wr 1 D) ⟨_,_,hD,rfl⟩
    have e : (wr 1 D).toLinearMap =
        LinearMap.pi (fun j => (D j).toLinearMap.comp (LinearMap.proj j)) := by
      apply LinearMap.ext
      intro v
      rfl
    rw [e,LinearMap.det_pi, Finset.prod_eq_single i] at hv
    · simpa [D] using hv
    · intro j _ hj
      rw [show D j = 1 by simp [D,hj]]
      exact LinearMap.det_id
    · simp
  · intro B fb le x hx
    have inc : wreath T A ≤ wreath T B := by
      rintro _ ⟨D,s,hD,rfl⟩
      exact ⟨_,_,fun j => le (hD j),rfl⟩
    have hh := ma (wreath T B) (wreath_count B).1 inc
    obtain ⟨D,s,hD,he⟩ := hh (show wr 1 (fun _ => x) ∈ wreath T B from
      ⟨_,_,fun _ => hx,rfl⟩)
    exact (congrFun (wr_unique he).1 i) ▸ hD i
end Wreath

end MainStructures
section Stabilizer

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℚ V]
variable (R : Γ →* (V ≃ₗ[ℚ] V)) (W : Submodule ℚ V)

def blockStab : Subgroup Γ where
  carrier := {g | shift R g W = W}
  one_mem' := shift_one R W
  mul_mem' := by
    intro g k hg hk
    change shift R (g*k) W = W
    rw [shift_mul, show shift R k W = W from hk]
    exact hg
  inv_mem' := by
    intro g hg
    change shift R g⁻¹ W = W
    calc
      _ = shift R g⁻¹ (shift R g W) := congrArg _ (show shift R g W = W from hg).symm
      _ = _ := by rw [← shift_mul, inv_mul_cancel, shift_one]

noncomputable def restrictStab : blockStab R W →* AutQ W where
  toFun g := (R g.val).ofSubmodules W W g.property
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change R 1 v.val = v.val
    rw [map_one]; rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change R (g.val*h.val) v.val = R g.val (R h.val v.val)
    rw [map_mul,LinearEquiv.mul_apply]

lemma restriction_mem (g : Γ) (h : shift R g W = W) :
    ∃ a ∈ (restrictStab R W).range, ∀ v : W, R g v.val = (a v).val :=
  ⟨_,⟨⟨g,h⟩,rfl⟩,fun _ => rfl⟩

lemma orbit_action (r : translates R W → Γ)
    (hr : ∀ j, shift R (r j) W = j.val) (g : Γ) :
    ∃ u ∈ wreath (translates R W) (restrictStab R W).range, ∀ x : translates R W → W,
      ∀ [Fintype (translates R W)],
      R g (∑ j, R (r j) (x j).val) = ∑ j, R (r j) (u x j).val := by
  let T := translates R W
  have closed (k : Γ) (X : T) : shift R k X.val ∈ T :=
    ⟨k*r X, by change shift R (k * r X) W = _; rw [shift_mul,hr]⟩
  let s : Equiv.Perm T := {
    toFun := fun X => ⟨_,closed g⁻¹ X⟩
    invFun := fun X => ⟨_,closed g X⟩
    left_inv := by
      intro X
      apply Subtype.ext
      change shift R g (shift R g⁻¹ X.val) = X.val
      rw [← shift_mul,mul_inv_cancel,shift_one]
    right_inv := by
      intro X
      apply Subtype.ext
      change shift R g⁻¹ (shift R g X.val) = X.val
      rw [← shift_mul,inv_mul_cancel,shift_one] }
  have hz (j : T) : shift R ((r j)⁻¹ * (g * r (s j))) W = W := by
    rw [shift_mul,shift_mul,hr]
    change shift R (r j)⁻¹ (shift R g (shift R g⁻¹ j.val)) = W
    rw [← shift_mul R g g⁻¹,mul_inv_cancel,shift_one,← hr j,← shift_mul,inv_mul_cancel,shift_one]
  choose D hD act using fun j => restriction_mem R W _ (hz j)
  refine ⟨wr s D,⟨D,s,hD,rfl⟩,?_⟩
  intro x ft
  rw [map_sum, ← Equiv.sum_comp s (fun k => R g (R (r k) (x k).val))]
  apply Finset.sum_congr rfl
  intro j _
  change R g (R (r (s j)) (x (s j)).val) = R (r j) (D j (x (s j))).val
  rw [← act,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
      mul_inv_cancel_left]

lemma orbit_model [Finite Γ]
    (hw : freeBlock R W)
    (irr : ∀ U : Submodule ℚ V, (∀ g, shift R g U ≤ U) → U = ⊥ ∨ U = ⊤) :
    ∃ e : (translates R W → W) ≃ₗ[ℚ] V, ∀ g : Γ,
      ∃ u ∈ wreath (translates R W) (restrictStab R W).range, ∀ x, R g (e x) = e (u x) := by
  classical
  let T := translates R W
  have ft : Finite T := Set.finite_range _
  let _ : Fintype (translates R W) := Fintype.ofFinite T
  choose r hr using fun j : T => (show ∃ k, shift R k W = j.val from j.property)
  let F : (T → W) →ₗ[ℚ] V := {
    toFun := fun x => ∑ j, R (r j) (x j).val
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum] }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    let y (j : T) := R (r j) (x j).val
    have mem (j : T) : y j ∈ j.val := by
      have h : y j ∈ shift R (r j) W := ⟨_,(x j).property,rfl⟩
      rwa [hr] at h
    funext i
    have zero : y i = 0 := by
      apply Submodule.disjoint_def.mp (all_disjoint R hw i.property) _ (mem i)
      have eq : y i = -(∑ j ∈ Finset.univ.erase i, y j) :=
        eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ y (Finset.mem_univ i)).trans hx)
      rw [eq]
      apply Submodule.neg_mem
      refine Submodule.sum_mem _ (fun j hj => ?_)
      apply Submodule.mem_sSup_of_mem _ (mem j)
      exact ⟨j.property,fun e => (Finset.mem_erase.mp hj).1 (Subtype.ext e)⟩
    apply Subtype.ext
    exact (R (r i)).injective (zero.trans (map_zero _).symm)
  have stable (g : Γ) : shift R g (LinearMap.range F) ≤ LinearMap.range F := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨u,_,act⟩ := orbit_action R W r hr g
    exact ⟨u x,(act x).symm⟩
  have onto : Function.Surjective F := by
    apply LinearMap.range_eq_top.mp
    refine (irr _ stable).resolve_left ?_
    intro bad
    obtain ⟨v,hv,nv⟩ : ∃ v ∈ W, v ≠ (0 : V) := by
      by_contra! h
      exact hw.1 (eq_bot_iff.mpr fun x hx => h x hx)
    let x : T → W := fun _ => ⟨v,hv⟩
    have h : F x ∈ LinearMap.range F := ⟨x,rfl⟩
    rw [bad] at h
    have ex := inj ((show F x = 0 from h).trans (map_zero _).symm)
    exact nv (congrArg Subtype.val (congrFun ex ⟨W,1,shift_one R W⟩))
  refine ⟨LinearEquiv.ofBijective F ⟨inj,onto⟩,fun g => ?_⟩
  obtain ⟨u,hu,act⟩ := orbit_action R W r hr g
  exact ⟨u,hu,fun x => act x⟩
end Stabilizer

end Split495

open Split495 Matrix Module

theorem OMA.solution : OMA.R_oeis_a085495_R3.H2 := by
  classical
  intro n _ G fg hd hm bad
  let V := Fin n → ℚ
  let R := (matAut n).toMonoidHom.comp G.subtype
  have faith : Function.Injective R := (matAut n).injective.comp Subtype.val_injective
  have dim : finrank ℚ V = n := by simp [V]
  by_cases irr : ∀ U : Submodule ℚ V, (∀ g, shift R g U ≤ U) → U = ⊥ ∨ U = ⊤
  · have nofix : ¬ (∀ N : Subgroup G, N.Normal → ∀ L : Subgroup N, L.Normal →
        ∀ v : Fin n → ℚ, v ≠ 0 → (∀ x : L, x.val.val.val.val.mulVec v = v) → L = ⊥) :=
      fun h => bad ⟨irr,h⟩
    push Not at nofix
    obtain ⟨N,norm,L,ln,v,nv,fix,ne⟩ := nofix
    have hfix : fixedSpace R L ≠ ⊥ := by
      intro e
      have h : v ∈ fixedSpace R L := fun k hk => fix ⟨k,hk⟩
      rw [e] at h
      exact nv h
    obtain ⟨W,hw,proper⟩ := fixed_block R faith L ln ne hfix
    let T := translates R W
    have ft : Finite T := Set.finite_range _
    let _ : Fintype T := Fintype.ofFinite T
    have : Nonempty T := ⟨⟨W,1,shift_one R W⟩⟩
    have : Nontrivial W := by
      obtain ⟨w,hw',nw⟩ : ∃ w ∈ W, w ≠ (0 : V) := by
        by_contra! h
        exact hw.1 (eq_bot_iff.mpr fun x hx => h x hx)
      exact ⟨⟨⟨w,hw'⟩,0,fun he => nw (congrArg Subtype.val he)⟩⟩
    let A := (restrictStab R W).range
    have fA : Finite A := Set.finite_range _
    obtain ⟨e,cov⟩ := orbit_model R W hw irr
    obtain ⟨fin,order⟩ := wreath_count (T := T) A
    obtain ⟨full,size⟩ := realize G hd hm e (wreath T A) fin cov
    obtain ⟨B,fb,db,mb,eq⟩ := coordinates (wreath_factor A full)
    have lt : finrank ℚ W < n := (Submodule.finrank_lt proper).trans_eq dim
    refine ⟨_,finrank_pos,lt,B,fb,db,mb,Or.inr ⟨Nat.card T,Nat.card_pos,?_,?_⟩⟩
    · have ds : finrank ℚ (T → W) = n := e.finrank_eq.trans dim
      simpa [Module.finrank_pi_fintype,Nat.card_eq_fintype_card,mul_comm] using ds
    · rw [eq,size,order]
  · push Not at irr
    obtain ⟨W,le,nw,proper⟩ := irr
    have st (g) : shift R g W = W :=
      Submodule.eq_of_le_of_finrank_eq (le g) ((R g).submoduleMap W).finrank_eq.symm
    obtain ⟨U,comp,su⟩ := stable_complement R W st
    have nu : U ≠ ⊥ := by
      intro h
      exact proper (by simpa [h] using comp.codisjoint.eq_top)
    let A := (restrictStab R W).range
    let B := (restrictStab R U).range
    have fa : Finite A := Set.finite_range _
    have fb : Finite B := Set.finite_range _
    let e := W.prodEquivOfIsCompl U comp
    have cover : ∀ g : G, ∃ a ∈ (A.prod B).map direct, ∀ v, g.val.val *ᵥ e v = e (a v) := by
      intro g
      obtain ⟨a,ha,aa⟩ := restriction_mem R W _ (st g)
      obtain ⟨b,hb,ab⟩ := restriction_mem R U _ (su g)
      refine ⟨direct (a,b),⟨_,⟨ha,hb⟩,rfl⟩,?_⟩
      intro v
      change R g (v.1.val + v.2.val) = (a v.1).val + (b v.2).val
      rw [map_add,aa,ab]
    obtain ⟨full,size⟩ := realize G hd hm e _ (direct_finite A B) cover
    obtain ⟨ma,mb,count⟩ := direct_factors A B full
    obtain ⟨X,fx,dx,mx,ex⟩ := coordinates ma
    obtain ⟨Y,fy,dy,my,ey⟩ := coordinates mb
    have aw : 0 < finrank ℚ W := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp nw)
    have au : 0 < finrank ℚ U := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp nu)
    have lt := (Submodule.finrank_lt proper).trans_eq dim
    refine ⟨_,aw,lt,X,fx,dx,mx,Or.inl ⟨_,au,(Submodule.finrank_add_eq_of_isCompl comp).trans dim,
      Y,fy,dy,my,?_⟩⟩
    rw [ex,ey,size,count]
