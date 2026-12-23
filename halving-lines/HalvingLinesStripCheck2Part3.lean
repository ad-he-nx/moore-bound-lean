module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk24 : stripCertificateChunkCheck30 2 stripCertificate2 6144 = true := by
  decide +kernel

theorem stripCertificate2_chunk25 : stripCertificateChunkCheck30 2 stripCertificate2 6400 = true := by
  decide +kernel

theorem stripCertificate2_chunk26 : stripCertificateChunkCheck30 2 stripCertificate2 6656 = true := by
  decide +kernel

theorem stripCertificate2_chunk27 : stripCertificateChunkCheck30 2 stripCertificate2 6912 = true := by
  decide +kernel

theorem stripCertificate2_chunk28 : stripCertificateChunkCheck30 2 stripCertificate2 7168 = true := by
  decide +kernel

theorem stripCertificate2_chunk29 : stripCertificateChunkCheck30 2 stripCertificate2 7424 = true := by
  decide +kernel

theorem stripCertificate2_chunk30 : stripCertificateChunkCheck30 2 stripCertificate2 7680 = true := by
  decide +kernel

theorem stripCertificate2_chunk31 : stripCertificateChunkCheck30 2 stripCertificate2 7936 = true := by
  decide +kernel

end HalvingLines
