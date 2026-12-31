__attribute__((used)) static const unsigned char t[20]={0,0,0,1,2,3,5,7,9,11,14,17,20,24,28,32,36,41,46,51};
__attribute__((used)) static  unsigned char u[20]={1,1,1,0,3,2,4,6,8,10,15,16,21,25,29,33,37,40,47,50};
__attribute__((export_name("cc2lean_K"))) unsigned K(unsigned x){return x<20?t[x]:9;}
__attribute__((export_name("put"))) void put(unsigned a,unsigned char v){u[a%20]=v;}
